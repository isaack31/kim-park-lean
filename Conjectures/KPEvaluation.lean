import Conjectures.KPBlockSlots

/-! A certificate contains two rows each for factors, Newton coefficients
and the five selected capacities. The result is a pair of integer vectors
giving enclosures for the mass and the first four raw moments. -/
noncomputable section
namespace KimPark.Sharp.Cert
open Real Finset Set
set_option maxHeartbeats 2300000


structure Coeffs where
  fl : ℕ
  fu : ℕ
  bl : ℕ
  bu : ℕ

structure PrefixOK (m c : ℕ) (f : Coeffs) : Prop where
  idx : min m 11 = c
  forest : Encloses (fun j => F m (j+1)) f.fl f.fu
  trees : Encloses (B m m) f.bl f.bu

structure Table where
  fl : ℕ
  fu : ℕ
  bl : ℕ
  bu : ℕ
  sl : ℕ
  su : ℕ

structure Vec where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ
deriving DecidableEq

def result (a c b x w extra : ℕ) : Vec :=
  let v := fun k => raw c a x w k + extra
  ⟨full a b + 1430*extra + v 0, v 1, v 1 + v 2, v 1 + 3*v 2 + v 3,
    v 1 + 7*v 2 + 6*v 3 + v 4⟩

structure Covers (m : ℕ) (s y : ℝ) (l u : Vec) : Prop where
  m0 : Range (val m s y 0) l.v0 u.v0
  m1 : Range (val m s y 1) l.v1 u.v1
  m2 : Range (val m s y 2) l.v2 u.v2
  m3 : Range (val m s y 3) l.v3 u.v3
  m4 : Range (val m s y 4) l.v4 u.v4

def valid (c a x X : ℕ) (f : Coeffs) (t : Table) (l u : Vec) : Bool :=
  decide (read t.fl 0 = x) && decide (read t.fu 0 = X) &&
  checkFs (stop c) a f.fl f.fu t.fl t.fu &&
  checkBs (stop c) t.fl t.fu t.bl t.bu &&
  KPFinite.checks (fun i => slotTest c t.bl t.bu t.sl t.su (i-1)) 5 &&
  decide (result a c f.bl x t.sl 0 = l) && decide (result a c f.bu X t.su 1 = u)

theorem evaluate {m c x X : ℕ} {f : Coeffs} {s y : ℝ} {l u : Vec}
    (a : ℕ) (t : Table) (pr : PrefixOK m c f) (coord : s = (a:ℝ)/D)
    (q : s ≤ 0.25) (b : Range (exp y) x X) (e : exp y ≤ 2)
    (ok : valid c a x X f t l u = true) : Covers m s y l u := by
  subst s
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨w,z⟩,a1⟩,a2⟩,a3⟩,rfl⟩,rfl⟩ := ok
  have r := fs q pr.forest (y := y) (by rwa [w,z]) a1
  have rr := bs r a2
  have d := Dpos
  have hh (k : ℕ) (hk : k ≤ 4) :=
    mark_bounds pr.idx hk b (slots (by positivity) q e pr.idx rr
      (k := k) (l := t.sl) (u := t.su) (by
        simpa using KPFinite.checks_spec a3 (k+1) (by omega) (by omega)))
  obtain ⟨l0,u0⟩ := hh 0 (by decide)
  obtain ⟨l1,u1⟩ := hh 1 (by decide)
  obtain ⟨l2,u2⟩ := hh 2 (by decide)
  obtain ⟨l3,u3⟩ := hh 3 (by decide)
  obtain ⟨l4,u4⟩ := hh 4 (by decide)
  have hc := full_bound pr.trees q
  obtain ⟨v0,v1,v2,v3,v4⟩ := val_eq m ((a:ℝ)/D) y
  have z0 : mark m ((a:ℝ)/D) y 0 = (a/D)*rb m ((a:ℝ)/D) y m := by simp [mark]
  rw [← z0] at v0
  constructor <;> constructor <;>
    simp only [result,v0,v1,v2,v3,v4,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,
      Nat.cast_one,Nat.cast_ofNat] at * <;> linarith only
      [l0,u0,l1,u1,l2,u2,l3,u3,l4,u4,hc.1,hc.2]

end KimPark.Sharp.Cert
