import Growth

/-! The two reciprocal corrections approach the limiting ratio from opposite
sides. For the unrestricted palette the coefficient obstruction identifies
that limit with the supremum over all finite palettes. -/
noncomputable section
namespace KimPark.Increment
open Real MeasureTheory Set KimPark.Sharp Filter Topology
set_option maxHeartbeats 900000

theorem gap_of_lub {q : ℕ → ℝ} {C : ℝ}
    (inc : ∀ n : ℕ, 2 ≤ n →
      1/100 < (n:ℝ)^2*(q (n+1)-q n) ∧ (n:ℝ)^2*(q (n+1)-q n) < 20)
    (lub : IsLUB (q '' Ici 2) C) :
    Tendsto q atTop (𝓝 C) ∧ ∀ n : ℕ, 2 ≤ n →
      1/(100*(n:ℝ)) < C-q n ∧ C-q n < 20/((n:ℝ)-1) := by
  have up := strict_of_growth inc
  have lim : Tendsto q atTop (𝓝 C) := by
    rw [← Set.range_restrict] at lub
    exact (tendsto_comp_val_Ici_atTop (a := 2)).mp
      (tendsto_atTop_isLUB (Set.monotoneOn_iff_monotone.mp up.monotoneOn) lub)
  let lo (n : ℕ) := q n + (1/100)/(n:ℝ)
  let hi (n : ℕ) := q n + 20/((n:ℝ)-1)
  have step (n : ℕ) (hn : 2 ≤ n) : lo n < lo (n+1) ∧ hi (n+1) < hi n := by
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    have p : 0 < (n:ℝ) := by linarith
    have r : 0 < (n:ℝ)-1 := by linarith
    have a : (1/100)/(n:ℝ) - (1/100)/((n:ℝ)+1) ≤ (1/100)/(n:ℝ)^2 := by
      field_simp
      linarith
    have b : 20/(n:ℝ)^2 ≤ 20/((n:ℝ)-1) - 20/(n:ℝ) := by
      field_simp
      linarith
    have sq := sq_pos_of_pos p
    have l := (div_lt_iff₀' sq).mpr (inc n hn).1
    have u := (lt_div_iff₀' sq).mpr (inc n hn).2
    simp only [lo, hi, Nat.cast_succ, add_sub_cancel_right]
    constructor <;> linarith
  have lower : StrictMonoOn lo (Ici 2) :=
    strictMonoOn_of_lt_succ ordConnected_Ici (fun n _ hn _ => (step n hn).1)
  have upper : StrictAntiOn hi (Ici 2) :=
    strictAntiOn_of_succ_lt ordConnected_Ici (fun n _ hn _ => (step n hn).2)
  have limLo : Tendsto lo atTop (𝓝 C) := by
    simpa only [add_zero] using lim.add (tendsto_const_div_atTop_nhds_zero_nat (1/100))
  have limHi : Tendsto hi atTop (𝓝 C) := by
    have d : Tendsto (fun n : ℕ => 20 / ((n:ℝ)-1)) atTop (𝓝 0) := by
      simp only [sub_eq_add_neg]
      exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [add_zero] using lim.add d
  refine ⟨lim, ?_⟩
  intro n hn
  have hs : n+1 ∈ Ici 2 := le_trans hn (Nat.le_succ n)
  have a := (Set.monotoneOn_iff_monotone.mp lower.monotoneOn).ge_of_tendsto
    ((tendsto_comp_val_Ici_atTop (a := 2)).mpr limLo) ⟨n+1,hs⟩
  have b := (Set.antitoneOn_iff_antitone.mp upper.antitoneOn).le_of_tendsto
    ((tendsto_comp_val_Ici_atTop (a := 2)).mpr limHi) ⟨n+1,hs⟩
  rw [← div_div]
  exact ⟨lt_sub_iff_add_lt'.mpr ((step n hn).1.trans_le a),
    sub_lt_iff_lt_add'.mpr (b.trans_lt (step n hn).2)⟩

/-- A bound for the unrestricted ratios from order two already bounds
every coefficient of the unrestricted group series. -/
theorem unrestricted_lub :
    IsLUB (unrestrictedRatio '' Ici 2) (sSup ratios) := by
  constructor
  · rintro _ ⟨n,_,rfl⟩
    exact (unrestricted_strict (n-1)).le
  intro c hc
  obtain ⟨ρ,ξ,b,u,_,_,lub,_,_,_⟩ := KimPark.Sharp.sharp
  have ne : ratios.Nonempty := ⟨_,3,1,by decide,by decide,rfl⟩
  have pr : 0 < ρ := by linarith [b.left]
  have sm : HasSum (mass ρ) (1/(ρ*exp ξ)) := by
    rw [show 1/(ρ*exp ξ) = exp (-ξ)/ρ by rw [exp_neg]; field_simp]
    simpa only [mass, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ pr.ne'] using
      u.trees.div_const ρ
  rw [lub.csSup_eq ne, ← sm.tsum_eq]
  apply obstruction pr sm.summable
  intro j
  have pos := posF (max 3 j) j (le_max_left _ _)
  rw [(diagonal (max 3 j) j (le_max_right _ _)).1] at pos
  have bound : unrestrictedRatio (j+1) ≤ c := by
    by_cases h : 2 ≤ j+1
    · exact hc (mem_image_of_mem unrestrictedRatio h)
    · have eq : j+1 = 1 := by omega
      rw [eq, unrestricted_initial.1, ← unrestricted_initial.2]
      exact hc (mem_image_of_mem unrestrictedRatio (le_refl 2))
  simp only [unrestrictedRatio, Nat.add_sub_cancel] at bound
  exact (div_le_iff₀ pos).mp bound

theorem unrestricted_limit :
    Tendsto unrestrictedRatio atTop (𝓝 (sSup ratios)) ∧ ∀ n : ℕ, 2 ≤ n →
      1/(100*(n:ℝ)) < sSup ratios - unrestrictedRatio n ∧
      sSup ratios - unrestrictedRatio n < 20/((n:ℝ)-1) :=
  gap_of_lub unrestricted_growth unrestricted_lub

end KimPark.Increment
