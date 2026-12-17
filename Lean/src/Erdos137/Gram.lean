import Erdos137.Input
import Erdos137.Metric

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral NumberField
open scoped Matrix ComplexConjugate
namespace Erdos137.Beal
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def leading (X n : ℤ) : Fin 2 → ℤ := ![n*X,n]

def gram {d : ℕ} (pad : Fin d → Fin 2 → ℤ) (i j : Fin 2) : ℂ :=
  ∑ t, (pad t i : ℂ) * (pad t j : ℂ)

theorem xiEntry (B : BlockData) (n : ℤ) (hn : n ≠ 0)
    {d : ℕ} (pad : Fin d → Fin 2 → ℤ) (σ : K →+* ℂ) (i j : Fin 2) :
    (blockInput K B n hn pad).Xi σ i j =
      (if i = j then 1 else 0) +
      ((leading (B.a+B.m) n i : ℂ) * (leading (B.a+B.m) n j : ℂ) + gram pad i j) := by
  let X := (B.a : ℤ) + B.m
  have he (l : Fin 2) : σ (intRow K X n l : K) = (leading X n l : ℂ) := by
    fin_cases l <;> simp [intRow,leading]
  let T := (rows K X n pad).map (fun z => σ (z : K))
  change (1 + Tᴴ * T : Matrix (Fin 2) (Fin 2) ℂ) i j = _
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.conjTranspose_apply, T, Matrix.map_apply]
  change _ + ((∑ t : Fin (d+1), conj (σ (rows K X n pad (.inl t) i : K)) *
    σ (rows K X n pad (.inl t) j : K)) + ∑ t : Fin 2, conj (σ (rows K X n pad (.inr t) i : K)) *
    σ (rows K X n pad (.inr t) j : K)) = _
  rw [Fin.sum_univ_succ]
  simp [rows, he, gram]
  rfl

def pushRow {d : ℕ} (a b : ℤ) (pad : Fin d → Fin 2 → ℤ) :
    Fin (d+1) → Fin 2 → ℤ := Fin.cases ![a,b] pad

theorem gramPush {d : ℕ} (a b : ℤ) (pad : Fin d → Fin 2 → ℤ) (i j : Fin 2) :
    gram (pushRow a b pad) i j = (![a,b] i : ℂ) * (![a,b] j : ℂ) + gram pad i j := by
  rw [gram, Fin.sum_univ_succ]
  simp [pushRow,gram]

def padding (m X : ℕ) : Fin (m^2-1+11) → Fin 2 → ℤ :=
  let z := (m:ℤ)
  pushRow (8*z*X-5*z^2) (16*(X:ℤ)-8*z) <|
  pushRow z 2 <| pushRow z 2 <| pushRow z 2 <| pushRow z 2 <|
  pushRow z 2 <| pushRow z 2 <| pushRow z 2 <|
  pushRow z 1 <| pushRow z 1 <| pushRow 0 1 <|
    (fun _ : Fin (m^2-1) => ![1,0])


def scale (m X : ℝ) := (4*m)^2*((X-m/2)^2/(m/4)+m/4)+8*m

def metric (m s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(s*(5*m/4) : ℝ), (s*2 : ℝ); (s*2 : ℝ), (s*(4/m) : ℝ)]

def padded (K : Type) [Field K] [NumberField K]
    (B : BlockData) (hm : 1 ≤ B.m) : Input K :=
  blockInput K B (↑(4*B.m : ℕ)) (by positivity) (padding B.m (B.a+B.m))

set_option maxHeartbeats 2200000 in
theorem paddedXi (B : BlockData) (hm : 1 ≤ B.m) (σ : K →+* ℂ) :
    (padded K B hm).Xi σ = metric B.m (scale B.m (B.a+B.m : ℕ)) := by
  have hm' : 1 ≤ B.m ^ 2 := one_le_pow₀ hm
  have hm'' : (B.m : ℂ) ≠ 0 := by exact_mod_cast (by omega : B.m ≠ 0)
  ext i j : 1
  unfold padded
  rw [xiEntry]
  simp only [padding, gramPush]
  fin_cases i <;> fin_cases j <;>
    simp [gram,leading,metric,scale,Nat.cast_sub hm'] <;> field_simp <;> ring

end
end Erdos137.Beal
