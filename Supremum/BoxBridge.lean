import Finite
import Conjectures.KPEvaluation
import Conjectures.KPPointTests

/-! The first 56 coefficients come from the already certified counts
through order 1451. For all capacities at least eleven, the lower input
is the eleven-colour sequence and the upper input is the diagonal. -/
noncomputable section
namespace KimPark.Sharp.Cert
open Real Finset Set
set_option maxHeartbeats 2300000

open KPWide
open KPFinite.Window (wide)

def matchesRow (f b x y : ℕ) : Bool :=
  KPFinite.checks (fun i => decide (read x (i-1) = wide.coeff f i) &&
    decide (read y (i-1) = wide.coeff b (i-1))) 56

lemma matchesRow.atIndex {f b x y : ℕ} (ok : matchesRow f b x y = true)
    (j : ℕ) (h : j < 56) : read x j = wide.coeff f (j+1) ∧ read y j = wide.coeff b j := by
  unfold matchesRow at ok
  simpa only [Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel] using
    KPFinite.checks_spec ok (j+1) (by omega) (by omega)

lemma finite_input {m f x y : ℕ} {b : ℕ → ℕ} (h : wide.FiniteRows m f b)
    (p : 1 ≤ m) (q : m ≤ 11) (ok : matchesRow f (b m) x y = true)
    (j : ℕ) (hj : j < 56) : read x j = F m (j+1) ∧ read y j = B m m j := by
  have a := (canonical m).recurs.unique (certified h p (q.trans (by decide)))
  have e := matchesRow.atIndex ok j hj
  exact ⟨e.1.trans (a (j+1) (by change _ ≤ 1450; omega)).1.symm,
    e.2.trans ((a j (by change _ ≤ 1450; omega)).2 m le_rfl).symm⟩

theorem finite_prefix {m f x y : ℕ} {b : ℕ → ℕ} (h : wide.FiniteRows m f b)
    (p : 1 ≤ m) (q : m ≤ 11) (ok : matchesRow f (b m) x y = true) :
    PrefixOK m m ⟨x,x,y,y⟩ := by
  have r := finite_input h p q ok
  exact ⟨min_eq_left q,⟨fun i => forest_majorant m (i+1),
    fun j hj => (r j hj).1.le,fun j hj => (r j hj).1.ge⟩,
    ⟨finite_majorant m,fun j hj => (r j hj).2.le,fun j hj => (r j hj).2.ge⟩⟩

theorem wide_prefix {m x y X Y : ℕ} (hm : 11 ≤ m)
    (lo : matchesRow f11 (b11 11) x y = true)
    (hi : matchesRow fNone bNone X Y = true) :
    PrefixOK m 11 ⟨x,X,y,Y⟩ := by
  have l := finite_input rows11 (by decide) le_rfl lo
  have t := matchesRow.atIndex hi
  refine ⟨min_eq_right hm,⟨fun j => forest_majorant m (j+1),
    fun j hj => (l j hj).1.trans_le (mono hm _).1,?_⟩,
    ⟨finite_majorant m,fun j hj => (l j hj).2.trans_le (mono hm j).2,?_⟩⟩
  · intro j hj
    have le := (mono (Nat.le_max_left m (j+1)) (j+1)).1.trans_eq
      (diagonal _ _ (Nat.le_max_right m (j+1))).1
    exact le.trans_eq ((decodeInf rowsNone (j+1) (by change _ ≤ 1450; omega)).1.trans (t j hj).1.symm)
  · intro j hj
    exact (finite_le_diag m j).trans_eq
      ((decodeInf rowsNone j (by change _ ≤ 1450; omega)).2.trans (t j hj).2.symm)

lemma shifted_exp {x y : ℝ} {a b k : ℕ} {v : ℝ} (h : Range (exp y) a b)
    (p : 0 < v) (q : v ≤ 1) (e : exp y ≤ 2) (z : x = y+log v) (hv : v = 1/(k:ℝ))
    (hk : k ≠ 0) : Range (exp x) (a/k) (b/k+1) ∧ exp x ≤ 2 := by
  rw [z,exp_add,exp_log p]
  refine ⟨?_,(mul_le_of_le_one_right (exp_pos y).le q).trans e⟩
  rw [hv]
  constructor <;> rw [← mul_assoc,mul_one_div]
  · exact (Grid.floor_bounds a k (by omega)).1.trans
      (div_le_div_of_nonneg_right h.lower (by positivity))
  · rw [Nat.cast_add,Nat.cast_one]
    exact (div_le_div_of_nonneg_right h.upper (by positivity)).trans
      (Grid.floor_bounds b k (by omega)).2

end KimPark.Sharp.Cert
