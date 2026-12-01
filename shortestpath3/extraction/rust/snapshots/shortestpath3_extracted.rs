#[allow(unused_imports)] use std::rc::Rc;
#[allow(unused_imports)] use crate::rocq_reuse as __rocq_reuse;
use rocq_int63::{int63, Int63};
#[allow(unused_imports)] use rocq_array::{self as a, Array};

const _: () = { fn require_copy<T: Copy>() {} let _ = require_copy::<Int63>; };

pub enum answer<D: 'static> {
  Dist { distance: D },
  Impossible,
  MinusInfinity,
}

impl<D: Clone + 'static> Clone for answer<D> {
  fn clone(&self) -> Self {
    match self {
      answer::Dist { distance: __field0 } => answer::Dist { distance: Clone::clone(__field0) },
      answer::Impossible => answer::Impossible,
      answer::MinusInfinity => answer::MinusInfinity,
    }
  }
}

#[derive(Clone, Copy)]
pub enum sumbool {
  left,
  right,
}

const _: () = { fn require_copy<T: Copy>() {} let _ = require_copy::<bool>; };

pub type uint = Int63;

pub type sint = Int63;

// Rocq: Shortestpath3.shortestpath3_implem.INF
pub fn INF() -> Int63 {
  int63!(4611686018427387903)
}

// Rocq: Shortestpath3.shortestpath3_implem.bdec
pub fn bdec(b_1: bool) -> sumbool {
  if b_1 {
    sumbool::left
  } else {
    sumbool::right
  }
}

// Rocq: Corelib.Init.Datatypes.fst
pub fn fst<A: Clone + 'static, B: 'static>(p: (A, B)) -> A {
  let p_0_clone = Clone::clone(&p.0);
  std::mem::drop(p);
  p_0_clone
}

// Rocq: Corelib.Init.Datatypes.snd
pub fn snd<A: 'static, B: Clone + 'static>(p: (A, B)) -> B {
  let p_1_clone = Clone::clone(&p.1);
  std::mem::drop(p);
  p_1_clone
}

// Rocq: Shortestpath3.shortestpath3_implem.relax
// Variant: uncurried
pub fn relax(es: Array<((Int63, Int63), Int63)>, j: Int63, d: Array<Int63>, ch: bool) -> (Array<Int63>, bool) {
  let es_ref = &es;
  let tmp = es_ref.get_cloned(j);
  let du = d.get_cloned(fst::<Int63, Int63>(fst::<(Int63, Int63), Int63>(tmp)));
  if du == __rocq_global_7 {
    std::mem::drop(es);
    (d, ch)
  } else {
    let es_ref_1 = &es;
    let tmp_1 = es_ref_1.get_cloned(j);
    let v = snd::<Int63, Int63>(fst::<(Int63, Int63), Int63>(tmp_1));
    let es_ref_2 = &es;
    let tmp_2 = es_ref_2.get_cloned(j);
    let nd = du + snd::<(Int63, Int63), Int63>(tmp_2);
    let tmp_3 = d.get_cloned(v);
    if nd.ltsb(tmp_3) {
      std::mem::drop(es);
      (d.set(v, nd), true)
    } else {
      std::mem::drop(es);
      (d, ch)
    }
  }
}

// Rocq: Shortestpath3.shortestpath3_implem.edges_loop
// Variant: uncurried
pub fn edges_loop_1(es: Array<((Int63, Int63), Int63)>, m: Int63, j: Int63, d: Array<Int63>, ch: bool) -> (Array<Int63>, bool) {
  edges_loop(es, m, j, d, ch, ())
}

// Rocq: Shortestpath3.shortestpath3_implem.edges_loop (local: edges_loop)
// Variant: uncurried, lifted
pub fn edges_loop(es: Array<((Int63, Int63), Int63)>, m: Int63, j: Int63, d: Array<Int63>, ch: bool, _H: ()) -> (Array<Int63>, bool) {
  let tmp = j < m;
  match bdec(tmp) {
    sumbool::left => {
      let es_clone = Clone::clone(&es);
      let tmp_1 = relax(es_clone, j, d, ch);
      match tmp_1 {
        (v29, v31) => {
          edges_loop(es, m, j + int63!(1), v29, v31, ())
        },
      }
    },
    sumbool::right => {
      std::mem::drop(es);
      (d, ch)
    },
  }
}

// Rocq: Shortestpath3.shortestpath3_implem.rounds_loop
// Variant: uncurried
pub fn rounds_loop_1(es: Array<((Int63, Int63), Int63)>, m: Int63, R: Int63, k: Int63, d: Array<Int63>) -> Array<Int63> {
  rounds_loop(es, m, R, k, d, ())
}

// Rocq: Shortestpath3.shortestpath3_implem.rounds_loop (local: rounds_loop)
// Variant: uncurried, lifted
pub fn rounds_loop(es: Array<((Int63, Int63), Int63)>, m: Int63, R: Int63, k: Int63, d: Array<Int63>, _H: ()) -> Array<Int63> {
  let tmp = k < R;
  match bdec(tmp) {
    sumbool::left => {
      let es_clone = Clone::clone(&es);
      let tmp_1 = edges_loop_1(es_clone, m, int63!(0), d, false);
      match tmp_1 {
        (v35, v37) => {
          if v37 {
            rounds_loop(es, m, R, k + int63!(1), v35, ())
          } else {
            std::mem::drop(es);
            v35
          }
        },
      }
    },
    sumbool::right => {
      std::mem::drop(es);
      d
    },
  }
}

// Rocq: Corelib.Init.Datatypes.andb
// Variant: uncurried
pub fn andb(b1: bool, b2: bool) -> bool {
  if b1 {
    b2
  } else {
    false
  }
}

// Rocq: Corelib.Init.Datatypes.negb
pub fn negb(b_1: bool) -> bool {
  if b_1 {
    false
  } else {
    true
  }
}

// Rocq: Shortestpath3.shortestpath3_implem.seed_loop
// Variant: uncurried
pub fn seed_loop_1(es: Array<((Int63, Int63), Int63)>, d: Array<Int63>, m: Int63, j: Int63, mk: Array<Int63>, q: Array<Int63>, tl: Int63) -> ((Array<Int63>, Array<Int63>), Int63) {
  seed_loop(es, d, m, j, mk, q, tl, ())
}

// Rocq: Shortestpath3.shortestpath3_implem.seed_loop (local: seed_loop)
// Variant: uncurried, lifted
pub fn seed_loop(es: Array<((Int63, Int63), Int63)>, d: Array<Int63>, m: Int63, j: Int63, mk: Array<Int63>, q: Array<Int63>, tl: Int63, _H: ()) -> ((Array<Int63>, Array<Int63>), Int63) {
  let tmp = j < m;
  match bdec(tmp) {
    sumbool::left => {
      let es_ref = &es;
      let tmp_1 = es_ref.get_cloned(j);
      let du = d.get_cloned(fst::<Int63, Int63>(fst::<(Int63, Int63), Int63>(tmp_1)));
      let es_ref_1 = &es;
      let tmp_2 = es_ref_1.get_cloned(j);
      let v = snd::<Int63, Int63>(fst::<(Int63, Int63), Int63>(tmp_2));
      let tmp_3 = negb(du == __rocq_global_7);
      let es_ref_2 = &es;
      let tmp_4 = es_ref_2.get_cloned(j);
      let tmp_5 = du + snd::<(Int63, Int63), Int63>(tmp_4);
      let tmp_6 = d.get_cloned(v);
      let tmp_7 = andb(tmp_3, tmp_5.ltsb(tmp_6));
      let tmp_8 = mk.get_cloned(v);
      let tmp_9 = tmp_8 == int63!(0);
      if andb(tmp_7, tmp_9) {
        seed_loop(es, d, m, j + int63!(1), mk.set(v, int63!(1)), q.set(tl, v), tl + int63!(1), ())
      } else {
        seed_loop(es, d, m, j + int63!(1), mk, q, tl, ())
      }
    },
    sumbool::right => {
      std::mem::drop(es);
      std::mem::drop(d);
      ((mk, q), tl)
    },
  }
}

// Rocq: Shortestpath3.shortestpath3_implem.build_loop
// Variant: uncurried
pub fn build_loop_1(es: Array<((Int63, Int63), Int63)>, m: Int63, j: Int63, hd: Array<Int63>, nx: Array<Int63>) -> (Array<Int63>, Array<Int63>) {
  build_loop(es, m, j, hd, nx, ())
}

// Rocq: Shortestpath3.shortestpath3_implem.build_loop (local: build_loop)
// Variant: uncurried, lifted
pub fn build_loop(es: Array<((Int63, Int63), Int63)>, m: Int63, j: Int63, hd: Array<Int63>, nx: Array<Int63>, _H: ()) -> (Array<Int63>, Array<Int63>) {
  let tmp = j < m;
  match bdec(tmp) {
    sumbool::left => {
      let es_ref = &es;
      let tmp_1 = es_ref.get_cloned(j);
      let u = fst::<Int63, Int63>(fst::<(Int63, Int63), Int63>(tmp_1));
      let h = hd.get_cloned(u);
      build_loop(es, m, j + int63!(1), hd.set(u, j + int63!(1)), nx.set(j, h), ())
    },
    sumbool::right => {
      std::mem::drop(es);
      (hd, nx)
    },
  }
}

// Rocq: Shortestpath3.shortestpath3_implem.adj_loop
// Variant: uncurried
pub fn adj_loop_1(es: Array<((Int63, Int63), Int63)>, nx: Array<Int63>, e: Int63, mk: Array<Int63>, q: Array<Int63>, tl: Int63) -> ((Array<Int63>, Array<Int63>), Int63) {
  adj_loop(es, nx, e, mk, q, tl, ())
}

// Rocq: Shortestpath3.shortestpath3_implem.adj_loop (local: adj_loop)
// Variant: uncurried, lifted
pub fn adj_loop(es: Array<((Int63, Int63), Int63)>, nx: Array<Int63>, e: Int63, mk: Array<Int63>, q: Array<Int63>, tl: Int63, _H: ()) -> ((Array<Int63>, Array<Int63>), Int63) {
  let tmp = int63!(0) < e;
  match bdec(tmp) {
    sumbool::left => {
      let j = e - int63!(1);
      let es_ref = &es;
      let tmp_1 = es_ref.get_cloned(j);
      let v = snd::<Int63, Int63>(fst::<(Int63, Int63), Int63>(tmp_1));
      let e_ = nx.get_cloned(j);
      let tmp_2 = e_ < e;
      match bdec(tmp_2) {
        sumbool::left => {
          let tmp_3 = mk.get_cloned(v);
          if tmp_3 == int63!(0) {
            adj_loop(es, nx, e_, mk.set(v, int63!(1)), q.set(tl, v), tl + int63!(1), ())
          } else {
            adj_loop(es, nx, e_, mk, q, tl, ())
          }
        },
        sumbool::right => {
          std::mem::drop(nx);
          std::mem::drop(es);
          ((mk, q), tl)
        },
      }
    },
    sumbool::right => {
      std::mem::drop(es);
      std::mem::drop(nx);
      ((mk, q), tl)
    },
  }
}

// Rocq: Shortestpath3.shortestpath3_implem.bfs_loop
// Variant: uncurried
pub fn bfs_loop_1(es: Array<((Int63, Int63), Int63)>, hd: Array<Int63>, nx: Array<Int63>, n: Int63, h: Int63, mk: Array<Int63>, q: Array<Int63>, tl: Int63) -> Array<Int63> {
  bfs_loop(es, hd, nx, n, h, mk, q, tl, ())
}

// Rocq: Shortestpath3.shortestpath3_implem.bfs_loop (local: bfs_loop)
// Variant: uncurried, lifted
pub fn bfs_loop(es: Array<((Int63, Int63), Int63)>, hd: Array<Int63>, nx: Array<Int63>, n: Int63, h: Int63, mk: Array<Int63>, q: Array<Int63>, tl: Int63, _H: ()) -> Array<Int63> {
  let tmp = h < tl;
  match bdec(tmp) {
    sumbool::left => {
      let tmp_1 = h < n;
      match bdec(tmp_1) {
        sumbool::left => {
          let x = q.get_cloned(h);
          let tmp_2 = hd.get_cloned(x);
          let es_clone = Clone::clone(&es);
          let nx_clone = Clone::clone(&nx);
          let tmp_3 = adj_loop_1(es_clone, nx_clone, tmp_2, mk, q, tl);
          match tmp_3 {
            (v56, v58) => {
              match v56 {
                (v61, v63) => {
                  bfs_loop(es, hd, nx, n, h + int63!(1), v61, v63, v58, ())
                },
              }
            },
          }
        },
        sumbool::right => {
          std::mem::drop(es);
          std::mem::drop(hd);
          std::mem::drop(nx);
          std::mem::drop(q);
          mk
        },
      }
    },
    sumbool::right => {
      std::mem::drop(es);
      std::mem::drop(hd);
      std::mem::drop(nx);
      std::mem::drop(q);
      mk
    },
  }
}

// Rocq: Shortestpath3.shortestpath3_implem.answer_of
// Variant: uncurried
pub fn answer_of(d: Array<Int63>, mk: Array<Int63>, t: Int63) -> Rc<answer<Int63>> {
  let x = d.get_cloned(t);
  if x == __rocq_global_7 {
    std::mem::drop(mk);
    std::mem::drop(d);
    Rc::new(answer::<Int63>::Impossible)
  } else {
    let tmp = mk.get_cloned(t);
    if tmp == int63!(0) {
      std::mem::drop(mk);
      std::mem::drop(d);
      Rc::new(answer::<Int63>::Dist { distance: x })
    } else {
      std::mem::drop(mk);
      std::mem::drop(d);
      Rc::new(answer::<Int63>::MinusInfinity)
    }
  }
}

// Rocq: Shortestpath3.shortestpath3_implem.ans_loop
// Variant: uncurried
pub fn ans_loop_1(d: Array<Int63>, mk: Array<Int63>, qs: Array<Int63>, Q: Int63, i: Int63, out: Array<Rc<answer<Int63>>>) -> Array<Rc<answer<Int63>>> {
  ans_loop(d, mk, qs, Q, i, out, ())
}

// Rocq: Shortestpath3.shortestpath3_implem.ans_loop (local: ans_loop)
// Variant: uncurried, lifted
pub fn ans_loop(d: Array<Int63>, mk: Array<Int63>, qs: Array<Int63>, Q: Int63, i: Int63, out: Array<Rc<answer<Int63>>>, _H: ()) -> Array<Rc<answer<Int63>>> {
  let tmp = i < Q;
  match bdec(tmp) {
    sumbool::left => {
      let tmp_1 = qs.get_cloned(i);
      let d_clone = Clone::clone(&d);
      let mk_clone = Clone::clone(&mk);
      let a_1 = answer_of(d_clone, mk_clone, tmp_1);
      ans_loop(d, mk, qs, Q, i + int63!(1), out.set(i, a_1), ())
    },
    sumbool::right => {
      std::mem::drop(d);
      std::mem::drop(mk);
      std::mem::drop(qs);
      out
    },
  }
}

// Rocq: Shortestpath3.shortestpath3_implem.shortestpath3_impl
// Variant: uncurried
pub fn shortestpath3_impl(n: Int63, s: Int63, es: Array<((Int63, Int63), Int63)>, qs: Array<Int63>) -> Array<Rc<answer<Int63>>> {
  let m = es.length();
  let d0 = Array::<Int63>::make(n, __rocq_global_7).set(s, int63!(0));
  let tmp = n - int63!(1);
  let es_clone = Clone::clone(&es);
  let d = rounds_loop_1(es_clone, m, tmp, int63!(0), d0);
  let tmp_1 = Array::<Int63>::make(n, int63!(0));
  let tmp_2 = Array::<Int63>::make(n, int63!(0));
  let es_clone_1 = Clone::clone(&es);
  let d_clone = Clone::clone(&d);
  let tmp_3 = seed_loop_1(es_clone_1, d_clone, m, int63!(0), tmp_1, tmp_2, int63!(0));
  match tmp_3 {
    (v81, v83) => {
      match v81 {
        (v86, v88) => {
          let tmp_4 = Array::<Int63>::make(n, int63!(0));
          let tmp_5 = Array::<Int63>::make(m, int63!(0));
          let es_clone_2 = Clone::clone(&es);
          let tmp_6 = build_loop_1(es_clone_2, m, int63!(0), tmp_4, tmp_5);
          match tmp_6 {
            (v120, v122) => {
              let mk_ = bfs_loop_1(es, v120, v122, n, int63!(0), v86, v88, v83);
              let Q = qs.length();
              let tmp_7 = Array::<Rc<answer<Int63>>>::make(Q, Rc::new(answer::<Int63>::Impossible));
              ans_loop_1(d, mk_, qs, Q, int63!(0), tmp_7)
            },
          }
        },
      }
    },
  }
}
const __rocq_global_7: Int63 = int63!(4611686018427387903);