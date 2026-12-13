import Conjectures.KPWeightShift

/-! Positive expansions with bounded degree in the marking variable.
The index type can be a product or disjoint union. At the end we sum
over fibres to obtain weights indexed by the two actual degrees. -/
noncomputable section
namespace KimPark.Sharp
open Real Set
set_option maxHeartbeats 1400000

def monomial (o : ℕ) (u v c : ℝ) (i : Idx) :=
  c * exp ((i.1+o:ℝ)*u) * exp (i.2*v)

def PositiveSeries (o m : ℕ) (F : ℝ → ℝ → ℂ) : Prop :=
  ∃ (α : Type) (p : α → ℝ) (I : α → Idx), (∀ a, 0 ≤ p a) ∧ (∀ a, (I a).2 ≤ m) ∧
    ∀ u v : ℝ, u ≤ 0 → v ≤ 0 → ∃ y : ℝ, F u v = ↑y ∧
      HasSum (fun a => monomial o u v (p a) (I a)) y

namespace PositiveSeries
variable {o m n : ℕ} {F G : ℝ → ℝ → ℂ}

lemma const {c : ℝ} (p : 0 ≤ c) : PositiveSeries 0 m (fun _ _ => ↑c) := by
  refine ⟨Unit,fun _ => c,fun _ => (0,0),fun _ => p,fun _ => Nat.zero_le _,?_⟩
  intro u v _ _
  exact ⟨c,rfl,by simp [monomial]⟩

lemma add (f : PositiveSeries o m F) (g : PositiveSeries o m G) :
    PositiveSeries o m (fun u v => F u v + G u v) := by
  obtain ⟨A,p,I,hp,hi,s⟩ := f
  obtain ⟨B,q,J,hq,hj,t⟩ := g
  refine ⟨A ⊕ B,Sum.elim p q,Sum.elim I J,?_,?_,?_⟩
  · rintro (a|b)
    · exact hp a
    · exact hq b
  · rintro (a|b)
    · exact hi a
    · exact hj b
  intro u v a b
  obtain ⟨x,e,r⟩ := s u v a b
  obtain ⟨y,d,l⟩ := t u v a b
  refine ⟨x+y,by simp only [e,d,Complex.ofReal_add],?_⟩
  apply HasSum.sum
  · exact r
  · exact l

lemma mul (f : PositiveSeries 0 m F) (g : PositiveSeries 0 n G) :
    PositiveSeries 0 (m+n) (fun u v => F u v * G u v) := by
  obtain ⟨A,p,I,hp,hi,s⟩ := f
  obtain ⟨B,q,J,hq,hj,t⟩ := g
  refine ⟨A × B,fun a => p a.1*q a.2,fun a => ((I a.1).1+(J a.2).1,(I a.1).2+(J a.2).2),
    fun _ => mul_nonneg (hp _) (hq _),fun _ => Nat.add_le_add (hi _) (hj _),?_⟩
  intro u v a b
  obtain ⟨x,e,r⟩ := s u v a b
  obtain ⟨y,d,l⟩ := t u v a b
  refine ⟨x*y,by simp only [e,d,Complex.ofReal_mul],?_⟩
  have sm := r.summable.mul_of_nonneg l.summable
    (fun i => mul_nonneg (mul_nonneg (hp i) (exp_pos _).le) (exp_pos _).le)
    (fun i => mul_nonneg (mul_nonneg (hq i) (exp_pos _).le) (exp_pos _).le)
  apply (r.mul l sm).congr_fun
  intro i
  simp only [monomial,Nat.cast_add,Nat.cast_zero,add_zero,add_mul,exp_add]
  ring

lemma more (f : PositiveSeries o m F) (le : m ≤ n) : PositiveSeries o n F := by
  obtain ⟨A,p,I,hp,hi,s⟩ := f
  exact ⟨A,p,I,hp,fun a => (hi a).trans le,s⟩

lemma shift (f : PositiveSeries 0 m F) {x : ℝ} (hx : 0 ≤ x) :
    PositiveSeries 1 m (fun u v => ↑(x*exp u) * F u v) := by
  obtain ⟨A,p,I,hp,hi,s⟩ := f
  refine ⟨A,fun a => x*p a,I,fun _ => mul_nonneg hx (hp _),hi,?_⟩
  intro u v a b
  obtain ⟨y,e,r⟩ := s u v a b
  refine ⟨x*exp u*y,by simp only [e,Complex.ofReal_mul],?_⟩
  apply (r.mul_left (x*exp u)).congr_fun
  intro i
  simp only [monomial,Nat.cast_zero,Nat.cast_one,add_zero,add_mul,one_mul,exp_add]
  ring

lemma collect (f : PositiveSeries 1 m F) :
    ∃ t : Weights, (∀ i, m < i.2 → t.p i = 0) ∧
      ∀ u v : ℝ, u ≤ 0 → v ≤ 0 →
        HasSum (fun i => (monomial 1 u v (t.p i) i : ℂ)) (F u v) := by
  obtain ⟨A,p,I,hp,hi,s⟩ := f
  let c (i : Idx) := ∑' a : I ⁻¹' {i}, p a
  have nn (i) : 0 ≤ c i := tsum_nonneg fun _ => hp _
  have bound (i : Idx) (l : m < i.2) : c i = 0 := by
    have hz : ∀ a : I ⁻¹' {i}, p a = 0 := by
      intro a
      have e : I a = i := a.property
      have r := hi a
      rw [e] at r
      omega
    simp [c,hz]
  obtain ⟨M,_,z⟩ := s 0 0 le_rfl le_rfl
  have mass : HasSum c M := by
    have r : HasSum p M := by simpa [monomial] using z
    exact r.tsum_fiberwise I
  have moment (k : ℕ) : Summable (fun i => c i*(i.2:ℝ)^k) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (nn i) (by positivity)) ?_
      (mass.summable.mul_right ((m:ℝ)^k))
    intro i
    rcases le_or_gt i.2 m with le|gt
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast le) _) (nn i)
    · simp [bound i gt]
  have first : Summable (fun i => c i*i.2) := by simpa using moment 1
  refine ⟨⟨c,M,_,_,_,_,nn,mass,first.hasSum,(moment 2).hasSum,(moment 3).hasSum,
    (moment 4).hasSum⟩,bound,?_⟩
  intro u v a b
  obtain ⟨y,e,r⟩ := s u v a b
  rw [e]
  apply Complex.hasSum_ofReal.mpr
  apply (r.tsum_fiberwise I).congr_fun
  intro i
  change monomial 1 u v (c i) i = _
  unfold c
  rw [monomial,← tsum_mul_right,← tsum_mul_right]
  refine tsum_congr fun j => ?_
  have eq : I j = i := j.property
  rw [eq]
  rfl

end PositiveSeries
end KimPark.Sharp
