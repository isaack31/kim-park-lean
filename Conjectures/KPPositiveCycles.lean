import Conjectures.KPPositiveSeries
import Conjectures.KPCycleBounds
import Conjectures.KPBlockGap

/-! Positive expansions of the auxiliary cycle series. The base radius
x in this file is the outer radius, already multiplied by 1.018. -/
noncomputable section
namespace KimPark.Sharp
open Real Grid
set_option maxHeartbeats 1500000

private lemma scaled_power (x u : ℝ) (j k : ℕ) :
    ((x*exp u)^(j+1))^(k+2) =
      (x^(j+1))^(k+2) * exp (↑((j+1)*(k+2):ℕ)*u) := by
  rw [← pow_mul,← pow_mul,mul_pow,exp_nat_mul]

lemma cycle_double {b : ℕ → ℕ} (h : ∀ j, b j ≤ 8^(j+1))
    {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) :
    HasSum (fun i : Idx => term b x i.1 i.2) (cycleSum b x) := by
  have eq : (fun k => ∑' j, term b x k j) = level b x :=
    funext fun k => (level_sum h p q k).tsum_eq
  have s : Summable (fun i : Idx => term b x i.1 i.2) := by
    refine (summable_prod_of_nonneg (by intro i; unfold term; positivity)).mpr
      ⟨fun k => (level_sum h p q k).summable,?_⟩
    change Summable (fun k => ∑' j, term b x k j)
    rw [eq]
    exact (full_sum h p q).summable
  apply s.hasSum_iff.mpr
  rw [s.tsum_prod]
  exact (tsum_congr (fun k => (level_sum h p q k).tsum_eq)).trans (full_sum h p q).tsum_eq

lemma U_positive (m : ℕ) {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) :
    PositiveSeries 1 m (fun u _ => U m ↑(x*exp u)) := by
  refine ⟨Idx,fun i => term (B m m) x i.1 i.2,
    fun i => ((i.2+1)*(i.1+2)-1,0),fun i => by unfold term; positivity,
    fun _ => Nat.zero_le _,?_⟩
  intro u v a _
  refine ⟨cycleSum (B m m) (x*exp u),U_real _ _,?_⟩
  apply (cycle_double (finite_majorant m) (mul_nonneg p (exp_pos u).le)
    ((mul_le_of_le_one_right p (exp_le_one_iff.mpr a)).trans q)).congr_fun
  rintro ⟨k,j⟩
  have h : 1 ≤ (j+1)*(k+2) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  simp only [monomial,term,← Nat.cast_add,Nat.sub_add_cancel h,Nat.cast_zero,zero_mul,
    exp_zero,mul_one,scaled_power]
  ring

lemma repeat_positive (m k : ℕ) {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) :
    PositiveSeries 0 0 (fun u _ => repeatAt (fun j => F m (j+1)) k ↑(x*exp u)) := by
  let b := fun j => F m (j+1)
  refine ⟨ℕ,fun j => (b j:ℝ)*(x^(j+1))^(k+2),fun j => ((j+1)*(k+2),0),
    fun _ => by positivity,fun _ => le_rfl,?_⟩
  intro u v a _
  refine ⟨repetition b (x*exp u) k,?_,?_⟩
  · simp [repeatAt,repetition,b,sectorTerm,Complex.ofReal_tsum]
  · apply (repeat_inner (b := b) (fun j => forest_majorant m (j+1))
      (mul_nonneg p (exp_pos u).le)
      ((mul_le_of_le_one_right p (exp_le_one_iff.mpr a)).trans q) k).congr_fun
    intro j
    simp only [monomial,Nat.cast_zero,zero_mul,add_zero,exp_zero,mul_one,scaled_power,mul_assoc]

lemma factor_positive (m : ℕ) (η : ℝ) {x : ℝ} (p : 0 ≤ x) (q : x ≤ 0.25) (k : ℕ) :
    PositiveSeries 0 1 (fun u v => factor m ↑(x*exp u) ↑(η+v) k) := by
  cases k with
  | zero =>
    refine ⟨Unit,fun _ => exp η,fun _ => (0,1),fun _ => (exp_pos _).le,fun _ => le_rfl,?_⟩
    intro u v _ _
    exact ⟨exp (η+v),by simp [factor,Complex.ofReal_exp],by simp [monomial,exp_add]⟩
  | succ k =>
    have c := PositiveSeries.const (m := 0) (c := 1) zero_le_one
    simpa only [factor,smallForest,Complex.ofReal_one] using
      (c.add (repeat_positive m k p q)).more (show 0 ≤ 1 by decide)

end KimPark.Sharp
