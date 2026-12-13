import Conjectures.KPPositiveCycles
import Conjectures.KPFromCorners

/-! Construct the expansion for every palette. The only restrictions on
the parameters come from convergence of the repeated terms at the
outer radius. No critical equation is used here. -/
noncomputable section
namespace KimPark.Sharp
open Real Finset
set_option maxHeartbeats 1500000

lemma PositiveSeries.sum {m : ℕ} (f : ℕ → ℝ → ℝ → ℂ) (s : Finset ℕ)
    (h : ∀ i ∈ s, PositiveSeries 0 m (f i)) :
    PositiveSeries 0 m (fun u v => ∑ i ∈ s, f i u v) := by
  induction s using Finset.induction_on with
  | empty => simpa using PositiveSeries.const (m := m) (c := 0) le_rfl
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma block_positive (m : ℕ) (η : ℝ) {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) (j : ℕ) :
    PositiveSeries 0 j (fun u v => block m ↑(x*exp u) ↑(η+v) j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      simpa only [block,Complex.ofReal_one] using
        PositiveSeries.const (m := 0) (c := 1) zero_le_one
    | succ j =>
      let f (i : ℕ) (u v : ℝ) :=
        factor m ↑(x*exp u) ↑(η+v) i * block m ↑(x*exp u) ↑(η+v) (j-i)
      have a : ∀ i ∈ range (j+1), PositiveSeries 0 (j+1) (f i) := by
        intro i _
        exact ((factor_positive m η p q i).mul (ih (j-i) (by omega))).more (by omega)
      have c := PositiveSeries.const (m := 0) (c := (j+1:ℝ)⁻¹) (by positivity)
      simpa only [block_sum,f,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,
        Complex.ofReal_one,Nat.add_zero] using (PositiveSeries.sum f _ a).mul c

end KimPark.Sharp
