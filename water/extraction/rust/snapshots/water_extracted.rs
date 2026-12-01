#[allow(unused_imports)] use std::rc::Rc;
#[allow(unused_imports)] use crate::rocq_reuse as __rocq_reuse;
use rocq_int63::{int63, Int63};
#[allow(unused_imports)] use rocq_array::{self as a, Array};

const _: () = { fn require_copy<T: Copy>() {} let _ = require_copy::<Int63>; };

#[derive(Clone, Copy)]
pub enum sumbool {
  left,
  right,
}

const _: () = { fn require_copy<T: Copy>() {} let _ = require_copy::<bool>; };

pub type uint = Int63;

pub type pipe_array = Array<((Int63, Int63), Int63)>;

// Rocq: Water.water_implem.big
pub fn big() -> Int63 {
  int63!(4611686018427387903)
}

// Rocq: Water.water_implem.budget
pub fn budget() -> Int63 {
  int63!(1099511627776)
}

// Rocq: Water.water_implem.bdec
pub fn bdec(b_1: bool) -> sumbool {
  if b_1 {
    sumbool::left
  } else {
    sumbool::right
  }
}

// Rocq: Water.water_implem.add_pipe
// Variant: uncurried
pub fn add_pipe(m: Int63, r: Array<Int63>, a_1: Int63, b_1: Int63, c: Int63) -> Array<Int63> {
  let i1 = a_1 * m + b_1;
  let tmp = r.get_cloned(i1);
  let r1 = r.set(i1, tmp + c);
  let i2 = b_1 * m + a_1;
  let tmp_1 = r1.get_cloned(i2);
  r1.set(i2, tmp_1 + c)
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

// Rocq: Water.water_implem.init_loop
// Variant: uncurried
pub fn init_loop_1(pa: Array<((Int63, Int63), Int63)>, m: Int63, p: Int63, j: Int63, r: Array<Int63>) -> Array<Int63> {
  init_loop(pa, m, p, j, r, ())
}

// Rocq: Water.water_implem.init_loop (local: init_loop)
// Variant: uncurried, lifted
pub fn init_loop(pa: Array<((Int63, Int63), Int63)>, m: Int63, p: Int63, j: Int63, r: Array<Int63>, _H: ()) -> Array<Int63> {
  let tmp = j < p;
  match bdec(tmp) {
    sumbool::left => {
      let tmp_1 = j + int63!(1);
      let pa_ref = &pa;
      let tmp_2 = pa_ref.get_cloned(j);
      let tmp_3 = fst::<Int63, Int63>(fst::<(Int63, Int63), Int63>(tmp_2));
      let pa_ref_1 = &pa;
      let tmp_4 = pa_ref_1.get_cloned(j);
      let tmp_5 = snd::<Int63, Int63>(fst::<(Int63, Int63), Int63>(tmp_4));
      let pa_ref_2 = &pa;
      let tmp_6 = pa_ref_2.get_cloned(j);
      let tmp_7 = add_pipe(m, r, tmp_3, tmp_5, snd::<(Int63, Int63), Int63>(tmp_6));
      init_loop(pa, m, p, tmp_1, tmp_7, ())
    },
    sumbool::right => {
      std::mem::drop(pa);
      r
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

// Rocq: Water.water_implem.scan
// Variant: uncurried
pub fn scan_1(r: Array<Int63>, m: Int63, u: Int63, bu: Int63, v: Int63, par: Array<Int63>, bott: Array<Int63>, q: Array<Int63>, tail: Int63) -> (((Array<Int63>, Array<Int63>), Array<Int63>), Int63) {
  scan(r, m, u, bu, v, par, bott, q, tail, ())
}

// Rocq: Water.water_implem.scan (local: scan)
// Variant: uncurried, lifted
pub fn scan(r: Array<Int63>, m: Int63, u: Int63, bu: Int63, v: Int63, par: Array<Int63>, bott: Array<Int63>, q: Array<Int63>, tail: Int63, _H: ()) -> (((Array<Int63>, Array<Int63>), Array<Int63>), Int63) {
  let tmp = v < m;
  match bdec(tmp) {
    sumbool::left => {
      let x = r.get_cloned(u * m + v);
      let tmp_1 = par.get_cloned(v);
      let tmp_2 = tmp_1 == int63!(0);
      let tmp_3 = int63!(0) < x;
      if andb(tmp_2, tmp_3) {
        let tmp_4 = v + int63!(1);
        let tmp_5 = par.set(v, u);
        let tmp_6 = if bu < x {
          bu
        } else {
          x
        };
        scan(r, m, u, bu, tmp_4, tmp_5, bott.set(v, tmp_6), q.set(tail, v), tail + int63!(1), ())
      } else {
        scan(r, m, u, bu, v + int63!(1), par, bott, q, tail, ())
      }
    },
    sumbool::right => {
      std::mem::drop(r);
      (((par, bott), q), tail)
    },
  }
}

// Rocq: Water.water_implem.bfs_loop
// Variant: uncurried
pub fn bfs_loop_1(r: Array<Int63>, m: Int63, head: Int63, par: Array<Int63>, bott: Array<Int63>, q: Array<Int63>, tail: Int63) -> (Array<Int63>, Array<Int63>) {
  bfs_loop(r, m, head, par, bott, q, tail, ())
}

// Rocq: Water.water_implem.bfs_loop (local: bfs_loop)
// Variant: uncurried, lifted
pub fn bfs_loop(r: Array<Int63>, m: Int63, head: Int63, par: Array<Int63>, bott: Array<Int63>, q: Array<Int63>, tail: Int63, _H: ()) -> (Array<Int63>, Array<Int63>) {
  let tmp = head < m;
  match bdec(tmp) {
    sumbool::left => {
      let tmp_1 = head < tail;
      let tmp_2 = par.get_cloned(int63!(2));
      let tmp_3 = tmp_2 == int63!(0);
      if andb(tmp_1, tmp_3) {
        let u = q.get_cloned(head);
        let tmp_4 = bott.get_cloned(u);
        let r_clone = Clone::clone(&r);
        let tmp_5 = scan_1(r_clone, m, u, tmp_4, int63!(1), par, bott, q, tail);
        match tmp_5 {
          (v78, v80) => {
            match v78 {
              (v83, v85) => {
                match v83 {
                  (v88, v90) => {
                    bfs_loop(r, m, head + int63!(1), v88, v90, v85, v80, ())
                  },
                }
              },
            }
          },
        }
      } else {
        std::mem::drop(r);
        std::mem::drop(q);
        (par, bott)
      }
    },
    sumbool::right => {
      std::mem::drop(r);
      std::mem::drop(q);
      (par, bott)
    },
  }
}

// Rocq: Water.water_implem.bfs
// Variant: uncurried
pub fn bfs(r: Array<Int63>, m: Int63) -> (Array<Int63>, Array<Int63>) {
  let tmp = Array::<Int63>::make(m, int63!(0)).set(int63!(1), int63!(1));
  let tmp_1 = Array::<Int63>::make(m, int63!(0)).set(int63!(1), __rocq_global_380);
  let tmp_2 = Array::<Int63>::make(m, int63!(0));
  bfs_loop_1(r, m, int63!(0), tmp, tmp_1, tmp_2.set(int63!(0), int63!(1)), int63!(1))
}

// Rocq: Water.water_implem.walk
// Variant: uncurried
pub fn walk_1(par: Array<Int63>, m: Int63, d: Int63, r: Array<Int63>, cur: Int63, i: Int63) -> Array<Int63> {
  walk(par, m, d, r, cur, i, ())
}

// Rocq: Water.water_implem.walk (local: walk)
// Variant: uncurried, lifted
pub fn walk(par: Array<Int63>, m: Int63, d: Int63, r: Array<Int63>, cur: Int63, i: Int63, _H: ()) -> Array<Int63> {
  let tmp = i < m;
  match bdec(tmp) {
    sumbool::left => {
      if cur == int63!(1) {
        std::mem::drop(par);
        r
      } else {
        let u = par.get_cloned(cur);
        let i1 = u * m + cur;
        let tmp_1 = r.get_cloned(i1);
        let r1 = r.set(i1, tmp_1 - d);
        let i2 = cur * m + u;
        let tmp_2 = r1.get_cloned(i2);
        let r2 = r1.set(i2, tmp_2 + d);
        walk(par, m, d, r2, u, i + int63!(1), ())
      }
    },
    sumbool::right => {
      std::mem::drop(par);
      r
    },
  }
}

// Rocq: Water.water_implem.augment
// Variant: uncurried
pub fn augment_1(m: Int63, B: Int63, r: Array<Int63>, val: Int63, i: Int63) -> (Array<Int63>, Int63) {
  augment(m, B, r, val, i, ())
}

// Rocq: Water.water_implem.augment (local: augment)
// Variant: uncurried, lifted
pub fn augment(m: Int63, B: Int63, r: Array<Int63>, val: Int63, i: Int63, _H: ()) -> (Array<Int63>, Int63) {
  let tmp = i < B;
  match bdec(tmp) {
    sumbool::left => {
      let r_clone = Clone::clone(&r);
      let tmp_1 = bfs(r_clone, m);
      match tmp_1 {
        (v25, v27) => {
          let bott = &v25;
          let par = &v27;
          let tmp_2 = bott.get_cloned(int63!(2));
          if tmp_2 == int63!(0) {
            std::mem::drop(v25);
            std::mem::drop(v27);
            (r, val)
          } else {
            let d = par.get_cloned(int63!(2));
            std::mem::drop(v27);
            let tmp_3 = walk_1(v25, m, d, r, int63!(2), int63!(0));
            augment(m, B, tmp_3, val + d, i + int63!(1), ())
          }
        },
      }
    },
    sumbool::right => {
      (r, val)
    },
  }
}

// Rocq: Water.water_implem.imp_loop
// Variant: uncurried
pub fn imp_loop_1(ia: Array<((Int63, Int63), Int63)>, m: Int63, k: Int63, t: Int63, r: Array<Int63>, val: Int63, out: Array<Int63>) -> Array<Int63> {
  imp_loop(ia, m, k, t, r, val, out, ())
}

// Rocq: Water.water_implem.imp_loop (local: imp_loop)
// Variant: uncurried, lifted
pub fn imp_loop(ia: Array<((Int63, Int63), Int63)>, m: Int63, k: Int63, t: Int63, r: Array<Int63>, val: Int63, out: Array<Int63>, _H: ()) -> Array<Int63> {
  let tmp = t < k;
  match bdec(tmp) {
    sumbool::left => {
      let ia_ref = &ia;
      let tmp_1 = ia_ref.get_cloned(t);
      let tmp_2 = fst::<Int63, Int63>(fst::<(Int63, Int63), Int63>(tmp_1));
      let ia_ref_1 = &ia;
      let tmp_3 = ia_ref_1.get_cloned(t);
      let tmp_4 = snd::<Int63, Int63>(fst::<(Int63, Int63), Int63>(tmp_3));
      let ia_ref_2 = &ia;
      let tmp_5 = ia_ref_2.get_cloned(t);
      let r1 = add_pipe(m, r, tmp_2, tmp_4, snd::<(Int63, Int63), Int63>(tmp_5));
      let tmp_6 = augment_1(m, __rocq_global_573, r1, val, int63!(0));
      match tmp_6 {
        (v79, v81) => {
          let tmp_7 = t + int63!(1);
          let tmp_8 = out.set(t + int63!(1), v81);
          imp_loop(ia, m, k, tmp_7, v79, v81, tmp_8, ())
        },
      }
    },
    sumbool::right => {
      std::mem::drop(ia);
      std::mem::drop(r);
      out
    },
  }
}

// Rocq: Water.water_implem.water_impl
// Variant: uncurried
pub fn water_impl(n: Int63, pa: Array<((Int63, Int63), Int63)>, ia: Array<((Int63, Int63), Int63)>) -> Array<Int63> {
  let m = n + int63!(1);
  let p = pa.length();
  let tmp = m * m;
  let r = init_loop_1(pa, m, p, int63!(0), Array::<Int63>::make(tmp, int63!(0)));
  let tmp_1 = augment_1(m, __rocq_global_573, r, int63!(0), int63!(0));
  match tmp_1 {
    (v58, v60) => {
      let k = ia.length();
      let tmp_2 = Array::<Int63>::make(k + int63!(1), int63!(0)).set(int63!(0), v60);
      imp_loop_1(ia, m, k, int63!(0), v58, v60, tmp_2)
    },
  }
}
const __rocq_global_380: Int63 = int63!(4611686018427387903);
const __rocq_global_573: Int63 = int63!(1099511627776);