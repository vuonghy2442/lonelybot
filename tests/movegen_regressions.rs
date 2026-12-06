//! Directed late-stage regressions for C3 and C6 move generation.
//!
//! These are physically representable full 52-card midgame positions, not
//! claims of reachability from a particular initial deal. Every search uses
//! `NoPruner`; only the named historical StackPile deletion is reinstated for
//! the negative controls. Suits 0..3 are hearts/diamonds/clubs/spades; ranks
//! are A=0 through K=12.

use std::{collections::HashSet, num::NonZeroU8};

use lonelybot::{
    card::{Card, N_RANKS, N_SUITS},
    convert::convert_moves,
    deck::{Deck, N_DECK_CARDS, N_PILES},
    engine::SolitaireEngine,
    moves::Move,
    pruning::NoPruner,
    standard::{HiddenVec, PileVec, StandardSolitaire},
    state::{Encode, Solitaire},
};

const BUDGET: usize = 250_000;
const fn c(rank: u8, suit: u8) -> Card {
    Card::new(rank, suit)
}

#[rustfmt::skip]
const C6_BURIED: [Card; 15] = [
    c(3, 2), c(5, 2), c(11, 3), c(12, 3), // Pile 4, then Jh.
    c(11, 1), c(12, 1), c(10, 2), c(12, 0), c(7, 2), // Pile 5, then Jd.
    c(2, 2), c(8, 2), c(11, 2), c(6, 2), c(4, 2), c(9, 2), // Pile 6.
];

#[rustfmt::skip]
const C3_BURIED: [Card; 15] = [
    c(2, 2), c(6, 2), c(5, 2), c(3, 2), // Pile 4, then Jh.
    c(9, 2), c(12, 0), c(12, 1), c(11, 1), c(8, 2), // Pile 5, then Jd.
    c(11, 3), c(4, 2), c(10, 2), c(7, 2), c(11, 2), c(12, 3), // Pile 6.
];

fn fixture(buried: &[Card; 15]) -> StandardSolitaire {
    let mut hidden: [HiddenVec; N_PILES as usize] = Default::default();
    hidden[4].extend(buried[..4].iter().copied());
    hidden[5].extend(buried[4..9].iter().copied());
    hidden[6].extend(buried[9..].iter().copied());

    let mut open: [PileVec; N_PILES as usize] = Default::default();
    open[4].push(c(10, 0)); // Jh
    open[5].push(c(10, 1)); // Jd
    open[6].extend([c(12, 2), c(11, 0), c(10, 3)]); // Kc, Qh, Js

    // Match the original fixture's position map, although its stock is empty.
    let locked = [c(10, 0), c(10, 1), c(12, 2)];
    let template: [Card; N_DECK_CARDS as usize] = (0..N_RANKS)
        .flat_map(|rank| (0..N_SUITS).map(move |suit| c(rank, suit)))
        .filter(|card| !buried.contains(card) && !locked.contains(card))
        .take(N_DECK_CARDS as usize)
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
    let deck = Deck::from_midgame(&[], 0, NonZeroU8::MIN, &template);
    let game = StandardSolitaire::from_midgame(hidden, open, [10, 10, 2, 10], deck, true);
    assert_eq!(Solitaire::from(&game).encode(), 2_634_588_842);
    game
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cascade {
    C3,
    C6,
    Other,
}

fn raw_pile_stack(game: &SolitaireEngine<NoPruner>) -> Vec<Card> {
    game.list_moves()
        .iter()
        .filter_map(|m| match m {
            Move::PileStack(card) => Some(*card),
            _ => None,
        })
        .collect()
}

fn cascade(game: &SolitaireEngine<NoPruner>) -> Cascade {
    assert!(game.state().get_deck().is_empty());
    let pile_stack = raw_pile_stack(game);
    let heights: [u8; 4] =
        core::array::from_fn(|suit| game.state().get_stack().get(u8::try_from(suit).unwrap()));
    let red = heights[0].min(heights[1]);
    let black = heights[2].min(heights[3]);
    let safe_red = (red + 1).min(black) + 2;
    let safe_black = red.min(black + 1) + 2;
    if pile_stack.iter().any(|card| {
        card.rank()
            < if card.suit() < 2 {
                safe_red
            } else {
                safe_black
            }
    }) {
        return Cascade::Other; // C1 takes precedence.
    }

    let locked: Vec<_> = (0..N_PILES)
        .flat_map(|pile| game.state().get_hidden().get(pile).iter().copied())
        .collect();
    let redundant = pile_stack
        .iter()
        .filter(|card| !locked.contains(card))
        .count();
    if redundant >= 3 {
        Cascade::C3
    } else if redundant > 0
        && pile_stack
            .iter()
            .any(|card| pile_stack.contains(&card.swap_suit()))
    {
        Cascade::C6
    } else {
        Cascade::Other
    }
}

#[derive(Clone, Copy)]
enum Rule {
    Raw,
    Current,
    OldC3,
    OldC6,
}

fn search_moves(game: &SolitaireEngine<NoPruner>, rule: Rule) -> Vec<Move> {
    let mut moves: Vec<_> = if matches!(rule, Rule::Raw) {
        game.list_moves().iter().copied().collect()
    } else {
        game.list_moves_dom().iter().copied().collect()
    };
    let veto = match rule {
        Rule::OldC3 => cascade(game) == Cascade::C3,
        Rule::OldC6 => cascade(game) == Cascade::C6,
        _ => false,
    };
    if veto {
        moves.retain(|m| !matches!(m, Move::StackPile(_)));
    }
    moves
}

#[derive(Debug, PartialEq, Eq)]
enum Verdict {
    Win,
    Lose,
    Unknown,
}

struct Outcome {
    verdict: Verdict,
    path: Vec<Move>,
}

fn search_at(
    game: &mut SolitaireEngine<NoPruner>,
    rule: Rule,
    target: Option<Encode>,
    seen: &mut HashSet<Encode>,
    path: &mut Vec<Move>,
    visits: &mut usize,
) -> Verdict {
    if target.map_or_else(|| game.state().is_win(), |target| game.encode() == target) {
        return Verdict::Win;
    }
    if *visits >= BUDGET {
        return Verdict::Unknown;
    }
    if !seen.insert(game.encode()) {
        return Verdict::Lose;
    }
    *visits += 1;

    let mut unknown = false;
    for mv in search_moves(game, rule) {
        assert!(game.do_move(mv));
        path.push(mv);
        match search_at(game, rule, target, seen, path, visits) {
            Verdict::Win => return Verdict::Win,
            Verdict::Lose => {}
            Verdict::Unknown => unknown = true,
        }
        path.pop();
        assert!(game.undo_move());
    }
    if unknown {
        Verdict::Unknown
    } else {
        Verdict::Lose
    }
}

fn search_to(root: &Solitaire, rule: Rule, target: Option<Encode>) -> Outcome {
    let mut game = SolitaireEngine::<NoPruner>::from(root.clone());
    let mut path = Vec::new();
    let mut visits = 0;
    let verdict = search_at(
        &mut game,
        rule,
        target,
        &mut HashSet::new(),
        &mut path,
        &mut visits,
    );
    Outcome { verdict, path }
}

fn search(root: &Solitaire, rule: Rule) -> Outcome {
    search_to(root, rule, None)
}

fn check_fixture(standard: StandardSolitaire, old: Rule) {
    let root = Solitaire::from(&standard);
    assert_eq!(search(&root, Rule::Raw).verdict, Verdict::Win);
    let current = search(&root, Rule::Current);
    assert_eq!(current.verdict, Verdict::Win);
    let historical = search(&root, old);
    assert_eq!(
        historical.verdict,
        Verdict::Lose,
        "the exact historical omission must lose exhaustively, not hit the budget"
    );

    let mut replay = standard;
    convert_moves(&mut replay, &current.path).expect("abstract win must convert to standard play");
    assert!(replay.is_win());
}

#[test]
fn fully_locked_c6_keeps_filtered_stack_pile() {
    let standard = fixture(&C6_BURIED);
    let root = Solitaire::from(&standard);
    let game = SolitaireEngine::<NoPruner>::from(root);
    assert_eq!(cascade(&game), Cascade::C6);
    // Fully locked Jh/Jd pair plus independent unlocked Js.
    assert_eq!(raw_pile_stack(&game), [c(10, 0), c(10, 1), c(10, 3)]);
    let worry_backs: Vec<_> = game
        .list_moves_dom()
        .iter()
        .filter_map(|m| match m {
            Move::StackPile(card) => Some(*card),
            _ => None,
        })
        .collect();
    assert_eq!(worry_backs, [c(9, 3), c(9, 0), c(9, 1)]); // 10s, 10h, 10d

    check_fixture(standard, Rule::OldC6);
}

#[test]
fn residual_c3_keeps_filtered_stack_pile_before_pair_rules() {
    let standard = fixture(&C3_BURIED);
    check_fixture(standard, Rule::OldC3);

    // Reach the independently pinned decisive state through current moves,
    // without hard-coding a long abstract replay.
    let root = Solitaire::from(&fixture(&C3_BURIED));
    let prefix = search_to(&root, Rule::Current, Some(747_143_816));
    assert_eq!(prefix.verdict, Verdict::Win);
    let mut game = SolitaireEngine::<NoPruner>::from(root);
    for &mv in &prefix.path {
        assert!(game.do_move(mv));
    }
    assert_eq!(game.encode(), 747_143_816);
    assert_eq!(cascade(&game), Cascade::C3);
    let heights: [u8; 4] =
        core::array::from_fn(|suit| game.state().get_stack().get(u8::try_from(suit).unwrap()));
    assert_eq!(heights, [8, 8, 2, 8]);
    // Redundant 9h/9d/9s includes a pair, but C3 takes precedence.
    assert_eq!(raw_pile_stack(&game), [c(8, 0), c(8, 1), c(8, 3)]);

    assert_eq!(search_moves(&game, Rule::OldC3), [Move::PileStack(c(8, 0))]);
    let worry_backs: Vec<_> = search_moves(&game, Rule::Current)
        .into_iter()
        .filter_map(|m| match m {
            Move::StackPile(card) => Some(card),
            _ => None,
        })
        .collect();
    assert_eq!(worry_backs, [c(7, 3), c(7, 0), c(7, 1)]); // Mask 0xe0000000.
    assert_eq!(search(game.state(), Rule::OldC3).verdict, Verdict::Lose);
    assert!(game.do_move(Move::StackPile(c(7, 3)))); // Restore only SP 8s.
    assert_eq!(search(game.state(), Rule::Current).verdict, Verdict::Win);
}
