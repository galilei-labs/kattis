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

pub struct lock_record<A: 'static> {
  pub lock_source: A,
  pub lock_target: A,
  pub lowest_badge: A,
  pub highest_badge: A,
}

impl<A: Clone + 'static> Clone for lock_record<A> {
  fn clone(&self) -> Self {
    match self {
      lock_record { lock_source: __field0, lock_target: __field1, lowest_badge: __field2, highest_badge: __field3 } => lock_record { lock_source: Clone::clone(__field0), lock_target: Clone::clone(__field1), lowest_badge: Clone::clone(__field2), highest_badge: Clone::clone(__field3) },
    }
  }
}

pub type uint = Int63;

pub type lock_array = Array<lock_record<Int63>>;

// Rocq: Securitybadge.securitybadge_implem.bdec
pub fn bdec(b_1: bool) -> sumbool {
  if b_1 {
    sumbool::left
  } else {
    sumbool::right
  }
}

// Rocq: Securitybadge.securitybadge_implem.mid_of
// Variant: uncurried
pub fn mid_of(m: Int63, w: Int63, lo: Int63) -> Int63 {
  let tmp = m - lo;
  if w < tmp {
    lo + w
  } else {
    m
  }
}

// Rocq: Securitybadge.securitybadge_implem.merge
// Variant: uncurried
pub fn merge_1(src: Array<Int63>, mid: Int63, hi: Int63, i: Int63, j: Int63, k: Int63, dst: Array<Int63>) -> Array<Int63> {
  merge(src, mid, hi, i, j, k, dst, ())
}

// Rocq: Securitybadge.securitybadge_implem.merge (local: merge)
// Variant: uncurried, lifted
pub fn merge(src: Array<Int63>, mid: Int63, hi: Int63, i: Int63, j: Int63, k: Int63, dst: Array<Int63>, _H: ()) -> Array<Int63> {
  let tmp = i < mid;
  match bdec(tmp) {
    sumbool::left => {
      let tmp_1 = j < hi;
      match bdec(tmp_1) {
        sumbool::left => {
          let tmp_2 = src.get_cloned(i);
          let tmp_3 = src.get_cloned(j);
          if tmp_2 <= tmp_3 {
            let tmp_4 = i + int63!(1);
            let tmp_5 = k + int63!(1);
            let tmp_6 = src.get_cloned(i);
            merge(src, mid, hi, tmp_4, j, tmp_5, dst.set(k, tmp_6), ())
          } else {
            let tmp_7 = j + int63!(1);
            let tmp_8 = k + int63!(1);
            let tmp_9 = src.get_cloned(j);
            merge(src, mid, hi, i, tmp_7, tmp_8, dst.set(k, tmp_9), ())
          }
        },
        sumbool::right => {
          let tmp_10 = i + int63!(1);
          let tmp_11 = k + int63!(1);
          let tmp_12 = src.get_cloned(i);
          merge(src, mid, hi, tmp_10, j, tmp_11, dst.set(k, tmp_12), ())
        },
      }
    },
    sumbool::right => {
      let tmp_13 = j < hi;
      match bdec(tmp_13) {
        sumbool::left => {
          let tmp_14 = j + int63!(1);
          let tmp_15 = k + int63!(1);
          let tmp_16 = src.get_cloned(j);
          merge(src, mid, hi, i, tmp_14, tmp_15, dst.set(k, tmp_16), ())
        },
        sumbool::right => {
          std::mem::drop(src);
          dst
        },
      }
    },
  }
}

// Rocq: Securitybadge.securitybadge_implem.pass
// Variant: uncurried
pub fn pass_1(src: Array<Int63>, m: Int63, w: Int63, lo: Int63, dst: Array<Int63>) -> Array<Int63> {
  pass(src, m, w, lo, dst, (), ())
}

// Rocq: Securitybadge.securitybadge_implem.pass (local: pass)
// Variant: uncurried, lifted
pub fn pass(src: Array<Int63>, m: Int63, w: Int63, lo: Int63, dst: Array<Int63>, _Hw: (), _H: ()) -> Array<Int63> {
  let tmp = lo < m;
  match bdec(tmp) {
    sumbool::left => {
      let mid = mid_of(m, w, lo);
      let hi = mid_of(m, w, mid);
      let src_clone = Clone::clone(&src);
      let tmp_1 = merge_1(src_clone, mid, hi, lo, mid, lo, dst);
      pass(src, m, w, hi, tmp_1, (), ())
    },
    sumbool::right => {
      std::mem::drop(src);
      dst
    },
  }
}

// Rocq: Securitybadge.securitybadge_implem.sort_loop
// Variant: uncurried
pub fn sort_loop_1(m: Int63, w: Int63, src: Array<Int63>, dst: Array<Int63>) -> Array<Int63> {
  sort_loop(m, w, src, dst, (), (), ())
}

// Rocq: Securitybadge.securitybadge_implem.sort_loop (local: sort_loop)
// Variant: uncurried, lifted
pub fn sort_loop(m: Int63, w: Int63, src: Array<Int63>, dst: Array<Int63>, _Hm: (), _Hw: (), _H: ()) -> Array<Int63> {
  let tmp = w < m;
  match bdec(tmp) {
    sumbool::left => {
      let tmp_1 = w + w;
      let src_clone = Clone::clone(&src);
      let tmp_2 = pass_1(src_clone, m, w, int63!(0), dst);
      sort_loop(m, tmp_1, tmp_2, src, (), (), ())
    },
    sumbool::right => {
      std::mem::drop(dst);
      src
    },
  }
}

// Rocq: Securitybadge.securitybadge_implem.msort
pub fn msort(a_1: Array<Int63>) -> Array<Int63> {
  let tmp = a_1.length();
  let tmp_1 = a_1.length();
  sort_loop_1(tmp, int63!(1), a_1, Array::<Int63>::make(tmp_1, int63!(0)))
}

// Rocq: Securitybadge.spec.Prelude.lock_source
pub fn lock_source<A: Clone + 'static>(l: lock_record<A>) -> A {
  let l_lock_source_clone = Clone::clone(&l.lock_source);
  std::mem::drop(l);
  l_lock_source_clone
}

// Rocq: Securitybadge.securitybadge_implem.source_at
// Variant: uncurried
pub fn source_at(a_1: Array<lock_record<Int63>>, i: Int63) -> Int63 {
  let a_ref = &a_1;
  let tmp = a_ref.get_cloned(i);
  std::mem::drop(a_1);
  lock_source::<Int63>(tmp)
}

// Rocq: Securitybadge.securitybadge_implem.keys_loop
// Variant: uncurried
pub fn keys_loop_1(xe: Array<lock_record<Int63>>, L: Int63, i: Int63, K: Array<Int63>) -> Array<Int63> {
  keys_loop(xe, L, i, K, ())
}

// Rocq: Securitybadge.securitybadge_implem.keys_loop (local: keys_loop)
// Variant: uncurried, lifted
pub fn keys_loop(xe: Array<lock_record<Int63>>, L: Int63, i: Int63, K: Array<Int63>, _H: ()) -> Array<Int63> {
  let tmp = i < L;
  match bdec(tmp) {
    sumbool::left => {
      let tmp_1 = i + int63!(1);
      let xe_clone = Clone::clone(&xe);
      let tmp_2 = (source_at(xe_clone, i) << int63!(13)) + i;
      keys_loop(xe, L, tmp_1, K.set(i, tmp_2), ())
    },
    sumbool::right => {
      std::mem::drop(xe);
      K
    },
  }
}

// Rocq: Securitybadge.securitybadge_implem.src_of
pub fn src_of(key: Int63) -> Int63 {
  key >> int63!(13)
}

// Rocq: Securitybadge.securitybadge_implem.st_loop
// Variant: uncurried
pub fn st_loop_1(K: Array<Int63>, p: Int63, st: Array<Int63>) -> Array<Int63> {
  st_loop(K, p, st, ())
}

// Rocq: Securitybadge.securitybadge_implem.st_loop (local: st_loop)
// Variant: uncurried, lifted
pub fn st_loop(K: Array<Int63>, p: Int63, st: Array<Int63>, _H: ()) -> Array<Int63> {
  let tmp = int63!(0) < p;
  match bdec(tmp) {
    sumbool::left => {
      let tmp_1 = p - int63!(1);
      let tmp_2 = K.get_cloned(p - int63!(1));
      st_loop(K, tmp_1, st.set(src_of(tmp_2), p - int63!(1)), ())
    },
    sumbool::right => {
      std::mem::drop(K);
      st
    },
  }
}

// Rocq: Securitybadge.spec.Prelude.lowest_badge
pub fn lowest_badge<A: Clone + 'static>(l: lock_record<A>) -> A {
  let l_lowest_badge_clone = Clone::clone(&l.lowest_badge);
  std::mem::drop(l);
  l_lowest_badge_clone
}

// Rocq: Securitybadge.securitybadge_implem.low_at
// Variant: uncurried
pub fn low_at(a_1: Array<lock_record<Int63>>, i: Int63) -> Int63 {
  let a_ref = &a_1;
  let tmp = a_ref.get_cloned(i);
  std::mem::drop(a_1);
  lowest_badge::<Int63>(tmp)
}

// Rocq: Securitybadge.spec.Prelude.highest_badge
pub fn highest_badge<A: Clone + 'static>(l: lock_record<A>) -> A {
  let l_highest_badge_clone = Clone::clone(&l.highest_badge);
  std::mem::drop(l);
  l_highest_badge_clone
}

// Rocq: Securitybadge.securitybadge_implem.high_at
// Variant: uncurried
pub fn high_at(a_1: Array<lock_record<Int63>>, i: Int63) -> Int63 {
  let a_ref = &a_1;
  let tmp = a_ref.get_cloned(i);
  std::mem::drop(a_1);
  highest_badge::<Int63>(tmp)
}

// Rocq: Securitybadge.securitybadge_implem.bnd_loop
// Variant: uncurried
pub fn bnd_loop_1(xe: Array<lock_record<Int63>>, L: Int63, i: Int63, B: Array<Int63>) -> Array<Int63> {
  bnd_loop(xe, L, i, B, ())
}

// Rocq: Securitybadge.securitybadge_implem.bnd_loop (local: bnd_loop)
// Variant: uncurried, lifted
pub fn bnd_loop(xe: Array<lock_record<Int63>>, L: Int63, i: Int63, B: Array<Int63>, _H: ()) -> Array<Int63> {
  let tmp = i < L;
  match bdec(tmp) {
    sumbool::left => {
      let tmp_1 = i + int63!(1);
      let tmp_2 = i + i + int63!(2);
      let xe_clone = Clone::clone(&xe);
      let tmp_3 = B.set(tmp_2, low_at(xe_clone, i));
      let tmp_4 = i + i + int63!(3);
      let xe_clone_1 = Clone::clone(&xe);
      bnd_loop(xe, L, tmp_1, tmp_3.set(tmp_4, high_at(xe_clone_1, i) + int63!(1)), ())
    },
    sumbool::right => {
      std::mem::drop(xe);
      B
    },
  }
}

// Rocq: Securitybadge.securitybadge_implem.idx_of
pub fn idx_of(key: Int63) -> Int63 {
  let tmp = key >> int63!(13);
  key - (tmp << int63!(13))
}

// Rocq: Securitybadge.spec.Prelude.lock_target
pub fn lock_target<A: Clone + 'static>(l: lock_record<A>) -> A {
  let l_lock_target_clone = Clone::clone(&l.lock_target);
  std::mem::drop(l);
  l_lock_target_clone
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

// Rocq: Securitybadge.securitybadge_implem.scan
// Variant: uncurried
pub fn scan_1(K: Array<Int63>, xe: Array<lock_record<Int63>>, L: Int63, u: Int63, k: Int63, stamp: Int63, p: Int63, vis: Array<Int63>, stk: Array<Int63>, sp: Int63) -> ((Array<Int63>, Array<Int63>), Int63) {
  scan(K, xe, L, u, k, stamp, p, vis, stk, sp, ())
}

// Rocq: Securitybadge.securitybadge_implem.scan (local: scan)
// Variant: uncurried, lifted
pub fn scan(K: Array<Int63>, xe: Array<lock_record<Int63>>, L: Int63, u: Int63, k: Int63, stamp: Int63, p: Int63, vis: Array<Int63>, stk: Array<Int63>, sp: Int63, _H: ()) -> ((Array<Int63>, Array<Int63>), Int63) {
  let tmp = p < L;
  match bdec(tmp) {
    sumbool::left => {
      let key = K.get_cloned(p);
      let tmp_1 = src_of(key);
      if tmp_1 == u {
        let i = idx_of(key);
        let xe_ref = &xe;
        let lock = xe_ref.get_cloned(i);
        let lock_clone = Clone::clone(&lock);
        let v = lock_target::<Int63>(lock_clone);
        let lock_clone_1 = Clone::clone(&lock);
        let tmp_2 = andb(lowest_badge::<Int63>(lock_clone_1) <= k, k <= highest_badge::<Int63>(lock));
        let tmp_3 = vis.get_cloned(v);
        let tmp_4 = andb(tmp_2, negb(tmp_3 == stamp));
        let tmp_5 = vis.length();
        let tmp_6 = v < tmp_5;
        if andb(tmp_4, tmp_6) {
          let tmp_7 = p + int63!(1);
          let tmp_8 = vis.set(v, stamp);
          scan(K, xe, L, u, k, stamp, tmp_7, tmp_8, stk.set(sp, v), sp + int63!(1), ())
        } else {
          scan(K, xe, L, u, k, stamp, p + int63!(1), vis, stk, sp, ())
        }
      } else {
        std::mem::drop(K);
        std::mem::drop(xe);
        ((vis, stk), sp)
      }
    },
    sumbool::right => {
      std::mem::drop(K);
      std::mem::drop(xe);
      ((vis, stk), sp)
    },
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

// Rocq: Securitybadge.securitybadge_implem.dfs
// Variant: uncurried
pub fn dfs_1(K: Array<Int63>, st: Array<Int63>, xe: Array<lock_record<Int63>>, L: Int63, k: Int63, stamp: Int63, vis: Array<Int63>, stk: Array<Int63>, sp: Int63) -> (Array<Int63>, Array<Int63>) {
  dfs(K, st, xe, L, k, stamp, vis, stk, sp, ())
}

// Rocq: Securitybadge.securitybadge_implem.dfs (local: dfs)
// Variant: uncurried, lifted
pub fn dfs(K: Array<Int63>, st: Array<Int63>, xe: Array<lock_record<Int63>>, L: Int63, k: Int63, stamp: Int63, vis: Array<Int63>, stk: Array<Int63>, sp: Int63, _H: ()) -> (Array<Int63>, Array<Int63>) {
  let tmp = int63!(0) < sp;
  match bdec(tmp) {
    sumbool::left => {
      let u = stk.get_cloned(sp - int63!(1));
      let tmp_1 = st.get_cloned(u);
      let tmp_2 = sp - int63!(1);
      let K_clone = Clone::clone(&K);
      let xe_clone = Clone::clone(&xe);
      let r = scan_1(K_clone, xe_clone, L, u, k, stamp, tmp_1, vis, stk, tmp_2);
      let r_clone = Clone::clone(&r);
      let tmp_3 = fst::<Array<Int63>, Array<Int63>>(fst::<(Array<Int63>, Array<Int63>), Int63>(r_clone));
      let r_clone_1 = Clone::clone(&r);
      dfs(K, st, xe, L, k, stamp, tmp_3, snd::<Array<Int63>, Array<Int63>>(fst::<(Array<Int63>, Array<Int63>), Int63>(r_clone_1)), snd::<(Array<Int63>, Array<Int63>), Int63>(r), ())
    },
    sumbool::right => {
      std::mem::drop(K);
      std::mem::drop(st);
      std::mem::drop(xe);
      (vis, stk)
    },
  }
}

// Rocq: Securitybadge.securitybadge_implem.count_loop
// Variant: uncurried
pub fn count_loop_1(K: Array<Int63>, st: Array<Int63>, xe: Array<lock_record<Int63>>, S: Array<Int63>, L: Int63, m: Int63, s: Int63, d: Int63, j: Int63, vis: Array<Int63>, stk: Array<Int63>, acc: Int63) -> Int63 {
  count_loop(K, st, xe, S, L, m, s, d, j, vis, stk, acc, ())
}

// Rocq: Securitybadge.securitybadge_implem.count_loop (local: count_loop)
// Variant: uncurried, lifted
pub fn count_loop(K: Array<Int63>, st: Array<Int63>, xe: Array<lock_record<Int63>>, S: Array<Int63>, L: Int63, m: Int63, s: Int63, d: Int63, j: Int63, vis: Array<Int63>, stk: Array<Int63>, acc: Int63, _H: ()) -> Int63 {
  let tmp = j < m;
  match bdec(tmp) {
    sumbool::left => {
      let p = S.get_cloned(j - int63!(1));
      let q = S.get_cloned(j);
      if p < q {
        let tmp_1 = vis.set(s, j);
        let tmp_2 = stk.set(int63!(0), s);
        let K_clone = Clone::clone(&K);
        let st_clone = Clone::clone(&st);
        let xe_clone = Clone::clone(&xe);
        let r = dfs_1(K_clone, st_clone, xe_clone, L, p, j, tmp_1, tmp_2, int63!(1));
        let tmp_3 = j + int63!(1);
        let r_clone = Clone::clone(&r);
        let tmp_4 = fst::<Array<Int63>, Array<Int63>>(r_clone);
        let r_clone_1 = Clone::clone(&r);
        let tmp_5 = snd::<Array<Int63>, Array<Int63>>(r_clone_1);
        let tmp_6 = fst::<Array<Int63>, Array<Int63>>(r);
        let tmp_7 = tmp_6.get_cloned(d);
        let tmp_8 = if tmp_7 == j {
          std::mem::drop(tmp_6);
          acc + (q - p)
        } else {
          std::mem::drop(tmp_6);
          acc
        };
        count_loop(K, st, xe, S, L, m, s, d, tmp_3, tmp_4, tmp_5, tmp_8, ())
      } else {
        count_loop(K, st, xe, S, L, m, s, d, j + int63!(1), vis, stk, acc, ())
      }
    },
    sumbool::right => {
      std::mem::drop(K);
      std::mem::drop(st);
      std::mem::drop(xe);
      std::mem::drop(S);
      std::mem::drop(vis);
      std::mem::drop(stk);
      acc
    },
  }
}

// Rocq: Securitybadge.securitybadge_implem.securitybadge_core
// Variant: uncurried
pub fn securitybadge_core(n: Int63, b_1: Int63, s: Int63, d: Int63, xe: Array<lock_record<Int63>>) -> Int63 {
  let L = xe.length();
  let tmp = Array::<Int63>::make(L, int63!(0));
  let xe_clone = Clone::clone(&xe);
  let K = msort(keys_loop_1(xe_clone, L, int63!(0), tmp));
  let tmp_1 = Array::<Int63>::make(n + int63!(2), L);
  let K_clone = Clone::clone(&K);
  let st = st_loop_1(K_clone, L, tmp_1);
  let m = L + L + int63!(2);
  let tmp_2 = Array::<Int63>::make(m, int63!(0)).set(int63!(0), int63!(1)).set(int63!(1), b_1 + int63!(1));
  let xe_clone_1 = Clone::clone(&xe);
  let S = msort(bnd_loop_1(xe_clone_1, L, int63!(0), tmp_2));
  count_loop_1(K, st, xe, S, L, m, s, d, int63!(1), Array::<Int63>::make(n + int63!(1), int63!(0)), Array::<Int63>::make(n + int63!(1), int63!(0)), int63!(0))
}

// Rocq: Securitybadge.securitybadge_implem.securitybadge_impl
// Variant: uncurried
pub fn securitybadge_impl(n: Int63, b_1: Int63, s: Int63, d: Int63, xe: Array<lock_record<Int63>>) -> Int63 {
  securitybadge_core(n, b_1, s, d, xe)
}
