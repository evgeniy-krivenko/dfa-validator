//! Проверка строгого включения языков регулярных выражений
//! и валидация приоритетов правил.

use regex_automata::{
    Anchored, Input,
    dfa::{Automaton, StartKind, dense},
    util::{primitives::StateID, start},
};
use std::collections::{HashMap, VecDeque};

/// Правило: регулярное выражение + приоритет (меньше = раньше применяется).
#[derive(Debug, Clone)]
pub struct Rule {
    pub name: String,
    pub pattern: String,
    pub priority: u32,
}

/// Результат сравнения двух языков.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LangRelation {
    /// L(a) == L(b)
    Equal,
    /// L(a) ⊊ L(b) — a строго вложен в b
    StrictlyIncludedInB,
    /// L(b) ⊊ L(a)
    StrictlyIncludedInA,
    /// Языки пересекаются, но ни один не вложен в другой, либо не пересекаются
    Incomparable,
}

/// Обёртка над DFA с метаданными, нужными для product-construction.
struct CompiledDfa {
    dfa: dense::DFA<Vec<u32>>,
    start: StateID,
}

impl CompiledDfa {
    fn new(pattern: &str) -> Result<Self, Box<dyn std::error::Error>> {
        // Оборачиваем в ^...$ через anchored-конфигурацию.
        // Поиск anchored и only_anchored => ^pattern$ семантика полного совпадения.
        let dfa = dense::DFA::builder()
            .configure(
                dense::DFA::config()
                    .start_kind(StartKind::Anchored)
                    // Без accelerator — нам нужны честные переходы.
                    .accelerate(false),
            )
            .build(pattern)?;

        // Стартовое состояние для anchored-поиска.
        let start_cfg = start::Config::new().anchored(Anchored::Yes);
        let start = dfa.start_state(&start_cfg)?;

        Ok(CompiledDfa { dfa, start })
    }

    /// Проверка «принимает ли DFA строку полностью», используется для sanity-тестов.
    #[allow(dead_code)]
    fn accepts(&self, haystack: &[u8]) -> bool {
        let input = Input::new(haystack).anchored(Anchored::Yes);
        let mut state = self.dfa.start_state_forward(&input).unwrap();
        for &b in haystack {
            state = self.dfa.next_state(state, b);
            if self.dfa.is_dead_state(state) {
                return false;
            }
        }
        state = self.dfa.next_eoi_state(state);
        self.dfa.is_match_state(state)
    }
}

/// Проверка L(a) ⊆ L(b) через product-construction.
///
/// Идея: L(a) ⊆ L(b)  ⟺  L(a) ∩ complement(L(b)) = ∅.
/// Мы строим product обоих DFA и BFS-ом ищем пару состояний (sa, sb),
/// в которой sa — принимающее в Da, а sb — НЕ принимающее в Db.
/// Если такая достижимая пара существует — включения нет, и эта пара
/// соответствует контрпримеру (строке из L(a) \ L(b)).
fn is_subset(a: &CompiledDfa, b: &CompiledDfa) -> bool {
    // Очередь пар состояний для BFS.
    let mut queue: VecDeque<(StateID, StateID)> = VecDeque::new();
    // Множество уже посещённых пар.
    let mut visited: std::collections::HashSet<(StateID, StateID)> =
        std::collections::HashSet::new();

    let start_pair = (a.start, b.start);
    queue.push_back(start_pair);
    visited.insert(start_pair);

    while let Some((sa, sb)) = queue.pop_front() {
        // Проверяем «принимающее в A И НЕ принимающее в B» с учётом EOI.
        // Моделируем конец входа: применяем EOI-переход к обоим.
        let sa_eoi = a.dfa.next_eoi_state(sa);
        let sb_eoi = b.dfa.next_eoi_state(sb);
        let a_accepts_here = a.dfa.is_match_state(sa_eoi);
        let b_accepts_here = b.dfa.is_match_state(sb_eoi);
        if a_accepts_here && !b_accepts_here {
            // Нашли строку, которую принимает A, но не принимает B.
            return false;
        }

        // Если A уже в dead-состоянии — ни одна продолжение строки не будет
        // принята A, значит пара не даст контрпримера; не расширяем.
        if a.dfa.is_dead_state(sa) {
            continue;
        }

        // Перебираем все байты алфавита.
        for byte in 0u16..=255u16 {
            let b_byte = byte as u8;
            let na = a.dfa.next_state(sa, b_byte);
            let nb = b.dfa.next_state(sb, b_byte);
            let pair = (na, nb);
            if visited.insert(pair) {
                queue.push_back(pair);
            }
        }
    }

    // Ни одной «плохой» пары не нашли — включение выполняется.
    true
}

/// Сравнение языков двух выражений.
pub fn compare_languages(
    pattern_a: &str,
    pattern_b: &str,
) -> Result<LangRelation, Box<dyn std::error::Error>> {
    let a = CompiledDfa::new(pattern_a)?;
    let b = CompiledDfa::new(pattern_b)?;

    let a_in_b = is_subset(&a, &b); // L(a) ⊆ L(b) ?
    let b_in_a = is_subset(&b, &a); // L(b) ⊆ L(a) ?

    Ok(match (a_in_b, b_in_a) {
        (true, true) => LangRelation::Equal,
        (true, false) => LangRelation::StrictlyIncludedInB,
        (false, true) => LangRelation::StrictlyIncludedInA,
        (false, false) => LangRelation::Incomparable,
    })
}

/// Нарушение приоритета.
#[derive(Debug)]
pub struct PriorityViolation {
    pub more_specific: String, // имя правила с меньшим языком
    pub more_general: String,  // имя правила с большим языком
    pub specific_priority: u32,
    pub general_priority: u32,
    pub message: String,
}

/// Главная проверка: для каждой пары правил с L(a) ⊊ L(b)
/// требуем priority(a) < priority(b).
pub fn validate_priorities(
    rules: &[Rule],
) -> Result<Vec<PriorityViolation>, Box<dyn std::error::Error>> {
    // Скомпилируем DFA один раз на каждое правило — экономим работу.
    let mut compiled: HashMap<usize, CompiledDfa> = HashMap::new();
    for (i, r) in rules.iter().enumerate() {
        compiled.insert(i, CompiledDfa::new(&r.pattern)?);
    }

    let mut violations = Vec::new();

    for i in 0..rules.len() {
        for j in (i + 1)..rules.len() {
            let a = &compiled[&i];
            let b = &compiled[&j];
            let a_in_b = is_subset(a, b);
            let b_in_a = is_subset(b, a);

            let rel = match (a_in_b, b_in_a) {
                (true, true) => LangRelation::Equal,
                (true, false) => LangRelation::StrictlyIncludedInB,
                (false, true) => LangRelation::StrictlyIncludedInA,
                (false, false) => LangRelation::Incomparable,
            };

            match rel {
                LangRelation::StrictlyIncludedInB => {
                    // L(i) ⊊ L(j): i — специфичное, j — общее.
                    // Требование: priority(i) < priority(j).
                    if rules[i].priority >= rules[j].priority {
                        violations.push(PriorityViolation {
                            more_specific: rules[i].name.clone(),
                            more_general: rules[j].name.clone(),
                            specific_priority: rules[i].priority,
                            general_priority: rules[j].priority,
                            message: format!(
                                "L({}) ⊊ L({}), но priority({})={} ≥ priority({})={}",
                                rules[i].name,
                                rules[j].name,
                                rules[i].name,
                                rules[i].priority,
                                rules[j].name,
                                rules[j].priority
                            ),
                        });
                    }
                }
                LangRelation::StrictlyIncludedInA => {
                    if rules[j].priority >= rules[i].priority {
                        violations.push(PriorityViolation {
                            more_specific: rules[j].name.clone(),
                            more_general: rules[i].name.clone(),
                            specific_priority: rules[j].priority,
                            general_priority: rules[i].priority,
                            message: format!(
                                "L({}) ⊊ L({}), но priority({})={} ≥ priority({})={}",
                                rules[j].name,
                                rules[i].name,
                                rules[j].name,
                                rules[j].priority,
                                rules[i].name,
                                rules[i].priority
                            ),
                        });
                    }
                }
                LangRelation::Equal | LangRelation::Incomparable => {
                    // Здесь порядок приоритетов — свободный выбор архитектора.
                    // Можно добавить отдельные предупреждения на Equal.
                }
            }
        }
    }

    Ok(violations)
}

// ----------------------- демонстрация -----------------------

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Пример 1: проверка одной пары.
    let r = compare_languages(r"admin@company\.com", r".+@company\.com")?;
    println!("admin@... vs .+@...  ->  {:?}", r);
    // Ожидаем StrictlyIncludedInB.

    let r = compare_languages(r"a+", r"a*")?;
    println!("a+ vs a*             ->  {:?}", r);
    // Ожидаем StrictlyIncludedInB: "a+" не принимает "", "a*" принимает.

    let r = compare_languages(r"[0-9]+", r"\d+")?;
    println!("[0-9]+ vs \\d+        ->  {:?}", r);
    // В Unicode \d шире [0-9], поэтому StrictlyIncludedInB.

    let r = compare_languages(r"cat|dog", r"dog|cat")?;
    println!("cat|dog vs dog|cat   ->  {:?}", r);
    // Ожидаем Equal.

    let r = compare_languages(r"foo", r"bar")?;
    println!("foo vs bar           ->  {:?}", r);
    // Ожидаем Incomparable.

    // Пример 2: валидация набора правил.
    let rules = vec![
        Rule {
            name: "admin".into(),
            pattern: r"admin@company\.com".into(),
            priority: 10, // специфичное, должно быть раньше
        },
        Rule {
            name: "corp".into(),
            pattern: r".+@company\.com".into(),
            priority: 20, // общее, позже
        },
        Rule {
            name: "any_email".into(),
            pattern: r".+@.+\..+".into(),
            priority: 5, // БАГ: слишком высокий приоритет для общего правила
        },
    ];

    println!("\n--- Валидация приоритетов ---");
    let violations = validate_priorities(&rules)?;
    if violations.is_empty() {
        println!("Все приоритеты согласованы.");
    } else {
        for v in &violations {
            println!("❌ {}", v.message);
        }
    }

    Ok(())
}
