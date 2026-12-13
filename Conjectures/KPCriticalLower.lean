import Conjectures.KPCertifiedPoint

/-! A lower bound on the supremum for the original quotient counts.
No input on the finite-palette critical points or contour is used. -/
noncomputable section
namespace KimPark.Sharp
open Real Set

def ratios : Set ℝ := {x | ∃ m n, 3 ≤ m ∧ 1 ≤ n ∧ x = (ratio m n : ℝ)}

theorem posF (m n : ℕ) (hm : 3 ≤ m) : (0:ℝ) < F m n := by
  have p := (KimPark.conjecture_4_2 m hm).2 (n+1) (by omega)
  rw [forestCard, Nat.add_sub_cancel] at p
  exact_mod_cast (show 0 < (canonical m).F n by omega)

theorem realRatio (m j : ℕ) : (ratio m (j+1) : ℝ) = (B m m j : ℝ) / F m j := by
  simp only [ratio,treeCard,forestCard,Species.tree,KPLower.Z,Nat.add_sub_cancel]
  push_cast
  rfl

structure UnrestrictedPoint (ρ ξ : ℝ) : Prop where
  trees : HasSum (fun j : ℕ => (groups j : ℝ)*ρ^(j+1)) (exp (-ξ))
  critical : cycleSum groups ρ = ξ - exp (-ξ)

/-- At every positive point of convergence the group sum is a lower
bound on every uniform upper bound for the actual finite-palette ratios. -/
theorem series_lower {ρ c : ℝ} (pr : 0 < ρ) (sm : Summable (mass ρ))
    (hc : c ∈ upperBounds ratios) : (∑' j, mass ρ j) ≤ c := by
  have coef (j : ℕ) : (groups j : ℝ) ≤ c * forest j := by
    let m := max 3 j
    have hm : 3 ≤ m := le_max_left _ _
    have h := hc (show (ratio m (j+1) : ℝ) ∈ ratios from ⟨m,j+1,hm,by omega,rfl⟩)
    rw [realRatio, div_le_iff₀ (posF _ _ hm)] at h
    obtain ⟨a,b⟩ := diagonal m j (le_max_right _ _)
    rwa [a,b] at h
  exact obstruction pr sm coef

theorem least_of_point {ρ ξ : ℝ} (pr : 0 < ρ) (u : UnrestrictedPoint ρ ξ)
    {c : ℝ} (hc : c ∈ upperBounds ratios) : 1/(ρ*exp ξ) ≤ c := by
  have sm : HasSum (mass ρ) (1/(ρ*exp ξ)) := by
    have h := u.trees.mul_right (1/ρ)
    rw [exp_neg, show (exp ξ)⁻¹*(1/ρ) = 1/(ρ*exp ξ) by field_simp] at h
    apply h.congr_fun
    intro j
    unfold mass
    rw [pow_succ]
    field_simp
  rw [← sm.tsum_eq]
  exact series_lower pr sm.summable hc

theorem critical_lower :
    ∃ ρ ξ : ℝ, Bracket ρ ξ ∧ UnrestrictedPoint ρ ξ ∧
      ∀ c ∈ upperBounds ratios, 1/(ρ*exp ξ) ≤ c := by
  obtain ⟨ρ,ξ,b,e,s⟩ := certified_unrestricted
  have u : UnrestrictedPoint ρ ξ := ⟨s,e⟩
  exact ⟨ρ,ξ,b,u,fun _ h => least_of_point (by linarith [b.left]) u h⟩

theorem supremum_bounds :
    2.3218642644 < sSup ratios ∧ sSup ratios ≤ 2.834 := by
  have ub : (2.834:ℝ) ∈ upperBounds ratios := by
    rintro _ ⟨m,n,hm,hn,rfl⟩
    have e := (Rat.cast_lt (K := ℝ)).mpr (KimPark.ratio_upper m n hm hn)
    push_cast at e
    linarith
  obtain ⟨ρ,ξ,b,_,l⟩ := critical_lower
  have ne : ratios.Nonempty := ⟨_,3,1,by decide,by decide,rfl⟩
  exact ⟨b.interval.1.trans_le (l _ (isLUB_csSup ne ⟨_,ub⟩).1),csSup_le ne ub⟩

end KimPark.Sharp
