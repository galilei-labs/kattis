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

pub type uint = Int63;

// Rocq: Corelib.Floats.PrimFloat.zero
pub fn zero() -> f64 {
  f64::from_bits(0u64)
}

// Rocq: Communicationssatellite.communicationssatellite_implem.bdec
pub fn bdec(b_1: bool) -> sumbool {
  if b_1 {
    sumbool::left
  } else {
    sumbool::right
  }
}

// Rocq: Communicationssatellite.communicationssatellite_implem.wloop
// Variant: uncurried
pub fn wloop_1<St: Clone + 'static>(hi: Int63, f: Rc<dyn Fn(Int63, St) -> St>, i: Int63, s: St) -> St {
  wloop::<St>(hi, f, i, s, ())
}

// Rocq: Communicationssatellite.communicationssatellite_implem.wloop (local: wloop)
// Variant: uncurried, lifted
pub fn wloop<St: Clone + 'static>(hi: Int63, f: Rc<dyn Fn(Int63, St) -> St>, i: Int63, s: St, _H: ()) -> St {
  let tmp = i < hi;
  match bdec(tmp) {
    sumbool::left => {
      let tmp_1 = i + int63!(1);
      let f_ref: &Rc<dyn Fn(Int63, St) -> St> = &f;
      let tmp_2 = f_ref(i, s);
      wloop::<St>(hi, f, tmp_1, tmp_2, ())
    },
    sumbool::right => {
      std::mem::drop(f);
      s
    },
  }
}

// Rocq: Communicationssatellite.communicationssatellite_implem.loop
// Variant: uncurried
pub fn loop_<St: Clone + 'static>(hi: Int63, f: Rc<dyn Fn(Int63, St) -> St>, i: Int63, s: St) -> St {
  wloop_1::<St>(hi, f, i, s)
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

// Rocq: Communicationssatellite.communicationssatellite_implem.dsq
// Variant: uncurried
pub fn dsq(x: Array<((Int63, Int63), Int63)>, i: Int63, j: Int63) -> Int63 {
  let x_ref = &x;
  let tmp = x_ref.get_cloned(i);
  let a_1 = fst::<(Int63, Int63), Int63>(tmp);
  let x_ref_1 = &x;
  let tmp_1 = x_ref_1.get_cloned(j);
  std::mem::drop(x);
  let b_1 = fst::<(Int63, Int63), Int63>(tmp_1);
  let a_clone = Clone::clone(&a_1);
  let tmp_2 = fst::<Int63, Int63>(a_clone);
  let b_clone = Clone::clone(&b_1);
  let dx = tmp_2 - fst::<Int63, Int63>(b_clone);
  let dy = snd::<Int63, Int63>(a_1) - snd::<Int63, Int63>(b_1);
  dx * dx + dy * dy
}

// Rocq: Communicationssatellite.communicationssatellite_implem.wt
// Variant: uncurried
pub fn wt(x: Array<((Int63, Int63), Int63)>, i: Int63, j: Int63) -> f64 {
  let x_clone = Clone::clone(&x);
  let tmp = rocq_float64::sqrt(rocq_float64::of_uint63(dsq(x_clone, i, j)));
  let x_ref = &x;
  let tmp_1 = x_ref.get_cloned(i);
  let tmp_2 = snd::<(Int63, Int63), Int63>(tmp_1);
  let x_ref_1 = &x;
  let tmp_3 = x_ref_1.get_cloned(j);
  std::mem::drop(x);
  rocq_float64::sub(tmp, rocq_float64::of_uint63(tmp_2 + snd::<(Int63, Int63), Int63>(tmp_3)))
}

// Rocq: Communicationssatellite.communicationssatellite_implem.init_step
// Variant: uncurried
pub fn init_step(x: Array<((Int63, Int63), Int63)>, v: Int63, key: Array<f64>) -> Array<f64> {
  let tmp = wt(x, int63!(0), v);
  key.set(v, tmp)
}

// Rocq: Communicationssatellite.communicationssatellite_implem.amin_step
// Variant: borrowed, uncurried
pub fn amin_step(n: Int63, inT: &Array<bool>, key: &Array<f64>, v: Int63, st: (Int63, f64)) -> (Int63, f64) {
  let n_1 = n;
  let v_1 = v;
  let st_1 = st;
  match &st_1 {
    (bv, b_1) => {
      if inT.get_cloned(v_1) {
        st_1
      } else {
        let bv_clone = Clone::clone(bv);
        if bv_clone == n_1 {
          std::mem::drop(st_1);
          let tmp = key.get_cloned(v_1);
          (v_1, tmp)
        } else {
          let tmp_1 = key.get_cloned(v_1);
          let b_clone = Clone::clone(b_1);
          if rocq_float64::ltb(tmp_1, b_clone) {
            std::mem::drop(st_1);
            let tmp_2 = key.get_cloned(v_1);
            (v_1, tmp_2)
          } else {
            st_1
          }
        }
      }
    },
  }
}

// Rocq: Communicationssatellite.communicationssatellite_implem.upd_step
// Variant: uncurried
pub fn upd_step(x: Array<((Int63, Int63), Int63)>, inT: Array<bool>, b_1: Int63, v: Int63, key: Array<f64>) -> Array<f64> {
  let tmp = inT.get_cloned(v);
  if tmp {
    std::mem::drop(x);
    std::mem::drop(inT);
    key
  } else {
    let wv = wt(x, b_1, v);
    let tmp_1 = key.get_cloned(v);
    if rocq_float64::ltb(wv, tmp_1) {
      std::mem::drop(inT);
      key.set(v, wv)
    } else {
      std::mem::drop(inT);
      key
    }
  }
}

// Rocq: Communicationssatellite.communicationssatellite_implem.prim_step
// Variant: borrowed, uncurried
pub fn prim_step(x: &Array<((Int63, Int63), Int63)>, n: Int63, _k: Int63, st: ((Array<bool>, Array<f64>), f64)) -> ((Array<bool>, Array<f64>), f64) {
  let n_1 = n;
  let st_1 = st;
  match st_1 {
    (v7, v9) => {
      match v7 {
        (v12, v14) => {
          let key = &v12;
          let inT = &v14;
          let key_clone = Clone::clone(key);
          let inT_clone = Clone::clone(inT);
          let callback: Rc<dyn Fn(Int63, (Int63, f64)) -> (Int63, f64)> = Rc::new({
            let __anf_capture_26 = n_1;
            move |v32: Int63, v33: (Int63, f64)| -> (Int63, f64) {
              let n = &__anf_capture_26;
              let key = &key_clone;
              let inT = &inT_clone;
              let tmp = amin_step(Clone::clone(n), key, inT, v32, v33);
              tmp
            }
          });
          let tmp_1 = (n_1, __rocq_global_358);
          let tmp_2 = loop_::<(Int63, f64)>(n_1, callback, int63!(0), tmp_1);
          match tmp_2 {
            (v67, _v69) => {
              let tmp_3 = inT.get_cloned(v67);
              let tot = rocq_float64::add(v9, tmp_3);
              let inT_1 = v12.set(v67, true);
              let x_clone = Clone::clone(x);
              let inT_clone_1 = Clone::clone(&inT_1);
              let callback_1: Rc<dyn Fn(Int63, Array<f64>) -> Array<f64>> = Rc::new({
                let __anf_capture_103 = v67;
                move |v105: Int63, v106: Array<f64>| -> Array<f64> {
                  let tmp_4 = Clone::clone(&x_clone);
                  let tmp_5 = Clone::clone(&inT_clone_1);
                  let tmp_6 = Clone::clone(&__anf_capture_103);
                  upd_step(tmp_4, tmp_5, tmp_6, v105, v106)
                }
              });
              let key_1 = loop_::<Array<f64>>(n_1, callback_1, int63!(0), v14);
              ((inT_1, key_1), tot)
            },
          }
        },
      }
    },
  }
}

// Rocq: Communicationssatellite.communicationssatellite_implem.comsat
pub fn comsat(x: Array<((Int63, Int63), Int63)>) -> f64 {
  let n = x.length();
  let inT = Array::<bool>::make(n, false).set(int63!(0), true);
  let x_clone = Clone::clone(&x);
  let callback: Rc<dyn Fn(Int63, Array<f64>) -> Array<f64>> = Rc::new({
    move |v28: Int63, v29: Array<f64>| -> Array<f64> {
      let tmp = Clone::clone(&x_clone);
      init_step(tmp, v28, v29)
    }
  });
  let tmp_1 = Array::<f64>::make(n, __rocq_global_358);
  let key = loop_::<Array<f64>>(n, callback, int63!(0), tmp_1);
  let callback_1: Rc<dyn Fn(Int63, ((Array<bool>, Array<f64>), f64)) -> ((Array<bool>, Array<f64>), f64)> = Rc::new({
    let __anf_capture_65 = x;
    let __anf_capture_67 = n;
    move |v69: Int63, v70: ((Array<bool>, Array<f64>), f64)| -> ((Array<bool>, Array<f64>), f64) {
      let x = &__anf_capture_65;
      let tmp_2 = prim_step(x, Clone::clone(&__anf_capture_67), v69, v70);
      tmp_2
    }
  });
  let tmp_3 = loop_::<((Array<bool>, Array<f64>), f64)>(n, callback_1, int63!(1), ((inT, key), __rocq_global_358));
  match tmp_3 {
    (v109, v111) => {
      match v109 {
        (v114, v116) => {
          std::mem::drop(v114);
          std::mem::drop(v116);
          v111
        },
      }
    },
  }
}
const __rocq_global_358: f64 = f64::from_bits(0u64);