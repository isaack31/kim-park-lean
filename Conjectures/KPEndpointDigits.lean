import Conjectures.KPDecode

/-! Downward rounding on the 10^(-18) grid. All four displayed integers
are checked by kernel reduction on the original packed coefficients. -/
namespace KimPark.Sharp.Grid
open KPFinite
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def scale : ℕ := 10^18
def den : ℕ := 10^11

def digit (a c k j : ℕ) :=
  let n := (j+1)*(k+2)
  c * scale * a^n / ((k+2)*den^n)

def tally (a : ℕ) (v : ℕ → ℕ) : ℕ :=
  evalSum (fun k => evalSum (fun j => digit a (v (j-1)) (k-1) (j-1)) 56) 25

theorem uLeft : tally 23868564645 (coeff bInf) = 36041781306782499 := by decide +kernel
theorem sLeft : tally 23868564645 (fun j => coeff fInf (j+1)) = 37953594279130893 := by decide +kernel
theorem uRight : tally 23868564646 (coeff bInf) = 36041781310294920 := by decide +kernel
theorem sRight : tally 23868564646 (fun j => coeff fInf (j+1)) = 37953594282992222 := by decide +kernel

end KimPark.Sharp.Grid
