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

pub type sint = Int63;

// Rocq: Polygonarea.polygonarea_implem.bdec
pub fn bdec(b_1: bool) -> sumbool {
  if b_1 {
    sumbool::left
  } else {
    sumbool::right
  }
}

// Rocq: Polygonarea.polygonarea_implem.add_edge
// Variant: uncurried
pub fn add_edge(acc: Int63, p: (Int63, Int63), q: (Int63, Int63)) -> Int63 {
  match p {
    (v4, v6) => {
      match q {
        (v9, v11) => {
          acc + v4 * v11 - v9 * v6
        },
      }
    },
  }
}

// Rocq: Polygonarea.polygonarea_implem.area_loop
// Variant: uncurried
pub fn area_loop_1(x: Array<(Int63, Int63)>, m: Int63, i: Int63, acc: Int63) -> Int63 {
  area_loop(x, m, i, acc, ())
}

// Rocq: Polygonarea.polygonarea_implem.area_loop (local: area_loop)
// Variant: uncurried, lifted
pub fn area_loop(x: Array<(Int63, Int63)>, m: Int63, i: Int63, acc: Int63, _H: ()) -> Int63 {
  let tmp = i < m;
  match bdec(tmp) {
    sumbool::left => {
      let tmp_1 = i + int63!(1);
      let x_ref = &x;
      let tmp_2 = x_ref.get_cloned(i);
      let tmp_3 = i + int63!(1);
      let x_ref_1 = &x;
      let tmp_4 = x_ref_1.get_cloned(tmp_3);
      area_loop(x, m, tmp_1, add_edge(acc, tmp_2, tmp_4), ())
    },
    sumbool::right => {
      std::mem::drop(x);
      acc
    },
  }
}

// Rocq: Polygonarea.polygonarea_implem.signed_area2_impl
pub fn signed_area2_impl(x: Array<(Int63, Int63)>) -> Int63 {
  let tmp = x.length();
  let m = tmp - int63!(1);
  let x_clone = Clone::clone(&x);
  let s = area_loop_1(x_clone, m, int63!(0), int63!(0));
  let x_ref = &x;
  let tmp_1 = x_ref.get_cloned(m);
  let x_ref_1 = &x;
  let tmp_2 = x_ref_1.get_cloned(int63!(0));
  std::mem::drop(x);
  add_edge(s, tmp_1, tmp_2)
}
