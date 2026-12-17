import LocalInactive
import CoverFlags

/- Adapted from Erdos364.CoverFieldLocal and the quadratic flag construction
of Erdos364.CoverFlags. A prime of exponent one now takes the zero-weight
coordinate flag. All charges here use the mixed-order parameters. -/
namespace Erdos137.Relative
open Erdos364 Erdos364.CoverField Erdos364.Quadratic NumberField
open OAI.NumberTheory.Transcendence.Arith Erdos364.Stability Real
open scoped Matrix
noncomputable section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {n : ℕ} {r : 𝓞 F}

def scaleW (n : ℕ) (p : Nat.Primes) :=
  Mixed.weight p.val (n.factorization p.val) * log p.val

theorem scaleW_nonneg (n : ℕ) (p : Nat.Primes) : 0 ≤ scaleW n p :=
  mul_nonneg ((mul_nonneg (by norm_num : (0:ℝ) ≤ 11/50) (Mixed.proximity_nonneg _ _)).trans
    (Mixed.weight_bounds _ _).1) (log_nonneg (by exact_mod_cast p.prop.one_lt.le))

theorem scaleC_nonneg (n : ℕ) (p : Nat.Primes) : 0 ≤ scaleC n p :=
  mul_nonneg (Mixed.proximity_nonneg _ _) (log_nonneg (by exact_mod_cast p.prop.one_lt.le))

theorem scaleD_le (n : ℕ) (p : Nat.Primes) : scaleD n p ≤ scaleC n p := by
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast p.prop.one_lt.le))
  unfold Mixed.weakJet Mixed.jet Mixed.proximity
  split_ifs <;> first | omega | linarith [le_max_left (0:ℝ) (3/2-(1:ℝ)/2)]

theorem projectedNorm {u q : E} {v : FinitePlace E} {p : ℕ} {i : Fin 12}
    (hn0 : 0 < n) (hp : p.Prime) (hv : v ∈ above E p) (hd : p^2 ∣ n)
    (hu : u^2 = 3) (hf : projected hu q n v i) :
    v (flagHot hu q i) = max 1 (v q) ∧ flagHot hu q i ≠ 0 ∧
      v (flagRatio hu q i) ≤ v ((n:E)/6) := by
  let : NormedField E := v.val.toNormedField
  let : IsUltrametricDist E :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le v)
  have hsmall : ‖(p:E)‖ < 1 := by
    rw [above,dite_eq_right hp.ne_zero,mem_places] at hv
    exact lt_of_le_of_ne (finite_nat v p) hv
  have hn : ‖(n:E)‖ < 1 := by
    obtain ⟨b,hb⟩ := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd
    rw [hb,Nat.cast_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one E b)).trans_lt hsmall
  have hl : v n < v 6 := active_lt hn0.ne' hp hsmall hd hn
  have hm : 0 < max 1 (v q) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have he : v (flagError hu q i) * v 6 ≤ v n * max 1 (v q) := by
    unfold projected at hf
    rw [map_mul,map_mul,mul_comm (v q)] at hf
    rwa [mul_max_of_nonneg _ _ (show 0 ≤ v n from v.val.nonneg _),mul_one]
  have hs : v (flagError hu q i) < max 1 (v q) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ v 6 from v.val.nonneg _)
    exact he.trans_lt (by rw [mul_comm _ (v 6)]; exact mul_lt_mul_of_pos_right hl hm)
  have ha : v (flagHot hu q i) = max 1 (v q) := by
    have H := norm_coordinates hu q i v
    exact le_antisymm ((le_max_left _ _).trans H.le)
      ((le_max_iff.mp H.ge).resolve_right hs.not_ge)
  have hp : 0 < v (flagHot hu q i) := ha.symm ▸ hm
  refine ⟨ha,FinitePlace.pos_iff.mp hp,?_⟩
  unfold flagRatio
  rw [map_div₀,map_div₀,div_le_div_iff₀ hp (FinitePlace.pos_iff.mpr (by norm_num)),ha]
  exact he

def mixedFlag (n : ℕ) (r : 𝓞 F) (hr : r^2 = 3) (q : E)
    (i : FinitePlace E → Fin 12) (v : FinPlace E) : Erdos364.Relative.Flag F where
  mat := if v.resPrime.val^2 ∣ n then flagMatrix hr (i v.mathlib)
    else if v.mathlib q ≤ 1 then 1 else !![0,1;-1,0]
  det := by
    split
    · exact flagMatrix_det _ _
    · split
      · exact Matrix.det_one
      · simp [Matrix.det_fin_two]
  w := scaleW n v.resPrime
  c := scaleC n v.resPrime
  d := scaleD n v.resPrime
  w_nonneg := scaleW_nonneg n _
  c_nonneg := scaleC_nonneg n _
  d_le := scaleD_le n _

variable (n : ℕ) (hr : r^2 = 3) (q : E) (i : FinitePlace E → Fin 12)
  (v : FinPlace E)

omit [Algebra F E] in
theorem mixedFlag_active (hv : v.resPrime.val^2 ∣ n) :
    (mixedFlag n r hr q i v).mat = flagMatrix hr (i v.mathlib) :=
  by simp only [mixedFlag,ite_eq_left (hv)]

theorem mixedFlag_alpha (hv : v.resPrime.val^2 ∣ n)
    (hu : (algebraMap F E (r:F))^2 = 3) :
    (mixedFlag n r hr q i v).α E 0 = embed hu (basis (i v.mathlib)).x ∧
    (mixedFlag n r hr q i v).α E 1 = embed hu (basis (i v.mathlib)).y := by
  unfold Erdos364.Relative.Flag.α
  rw [mixedFlag_active n hr q i v hv]
  exact ⟨order_map hr _,order_map hr _⟩

theorem mixedFlag_beta (hv : v.resPrime.val^2 ∣ n)
    (hu : (algebraMap F E (r:F))^2 = 3) :
    (mixedFlag n r hr q i v).β E 0 = embed hu (basis (i v.mathlib)).u ∧
    (mixedFlag n r hr q i v).β E 1 = embed hu (basis (i v.mathlib)).v := by
  unfold Erdos364.Relative.Flag.β
  rw [mixedFlag_active n hr q i v hv]
  exact ⟨order_map hr _,order_map hr _⟩

end
end Erdos137.Relative
#print axioms Erdos137.Relative.projectedNorm
#print axioms Erdos137.Relative.mixedFlag_alpha
