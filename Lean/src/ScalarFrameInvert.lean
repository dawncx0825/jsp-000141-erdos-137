import ScalarFrameClearing
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Coprime.Lemmas

namespace Erdos137.Scalar.Frame.Clear
open Finset Submodule NumberField Module
open scoped Classical
noncomputable section

variable {E I : Type} [Field E] [NumberField E]

theorem norm_bound (d : 𝓞 E) {B : ℝ} (hd : ∀ v : E →ₐ[ℚ] ℂ, ‖v (d:E)‖ ≤ B) :
    ((Algebra.norm ℤ d).natAbs:ℝ) ≤ B^(finrank ℚ E) := by
  have h : ‖algebraMap ℚ ℂ (Algebra.norm ℚ (d:E))‖ = ((Algebra.norm ℤ d).natAbs:ℝ) := by
    rw [← Algebra.coe_norm_int,map_intCast,Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]
  rw [← h,Algebra.norm_eq_prod_embeddings,norm_prod]
  exact (Finset.prod_le_prod₀ (s:=univ) (fun _ _ => norm_nonneg _) (fun v _ => hd v)).trans_eq (by simp)

theorem norm_dvd [IsGalois ℚ E] (d : 𝓞 E) : d ∣ (Algebra.norm ℤ d : 𝓞 E) := by
  have he : algebraMap (𝓞 ℚ) (𝓞 E) (RingOfIntegers.norm ℚ d) = (Algebra.norm ℤ d : 𝓞 E) := by
    rw [RingOfIntegers.ext_iff,RingOfIntegers.coe_algebraMap_norm,← Algebra.coe_norm_int,
      map_intCast]
    simp
  rw [← he]
  exact RingOfIntegers.dvd_norm ℚ d

variable [IsGalois ℚ E] [Fintype I]

theorem norm_clear (S : Set (I → 𝓞 E)) (y : I → 𝓞 E)
    (hy : liftRows (algebraMap (𝓞 E) E) y ∈ span E (liftRows (algebraMap (𝓞 E) E) '' S))
    {B : ℝ} (hb : 1 ≤ B) (hu : ∀ x ∈ S, ∀ (v : E →ₐ[ℚ] ℂ) i, ‖v (x i:E)‖ ≤ B) :
    ∃ m : ℤ, m ≠ 0 ∧ (m:𝓞 E) • y ∈ span (𝓞 E) S ∧
      (m.natAbs : ℝ) ≤ (2*B)^(3^(Fintype.card I)*finrank ℚ E) := by
  let ev (v : E →ₐ[ℚ] ℂ) := v.toRingHom.comp (algebraMap (𝓞 E) E)
  obtain ⟨d,hd,hs,hn⟩ := bounded (algebraMap (𝓞 E) E)
    (show Function.Injective _ from fun _ _ h => RingOfIntegers.ext h)
    ev univ S y hy (by simp) hb hu
  refine ⟨Algebra.norm ℤ d,Algebra.norm_ne_zero_iff.mpr hd,?_,?_⟩
  · obtain ⟨b,he⟩ := norm_dvd d
    rw [he,mul_comm,mul_smul]
    exact Submodule.smul_mem _ _ hs
  rw [pow_mul]
  have he : cost (univ : Finset I).card B ≤ (2*B)^(3^(Fintype.card I)) := by
    rw [card_univ]; exact cost_bound _ hb
  exact norm_bound d (fun v => (hn v).trans he)

theorem prime_clear (S : Set (I → 𝓞 E)) (y : I → 𝓞 E)
    (hy : liftRows (algebraMap (𝓞 E) E) y ∈ span E (liftRows (algebraMap (𝓞 E) E) '' S))
    {B : ℝ} (hb : 1 ≤ B) (hu : ∀ x ∈ S, ∀ (v : E →ₐ[ℚ] ℂ) i, ‖v (x i:E)‖ ≤ B)
    {p : ℕ} (hp : p.Prime)
    (h : (2*B)^(3^(Fintype.card I)*finrank ℚ E) < p) (L : ℕ) :
    ∃ (m a b : ℤ), (m:𝓞 E) • y ∈ span (𝓞 E) S ∧ a*m + b*(p:ℤ)^L = 1 := by
  obtain ⟨m,hm,hs,hn⟩ := norm_clear S y hy hb hu
  have ht : m.natAbs < p := by exact_mod_cast hn.trans_lt h
  have hc : IsCoprime m (p:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_comm,hp.coprime_iff_not_dvd]
    exact fun hd => ht.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hd)
  obtain ⟨a,b,he⟩ := (show IsCoprime m ((p:ℤ)^L) from hc.pow_right)
  exact ⟨m,a,b,hs,he⟩

theorem reduce (S : Set (I → 𝓞 E)) (y : I → 𝓞 E)
    (hy : liftRows (algebraMap (𝓞 E) E) y ∈ span E (liftRows (algebraMap (𝓞 E) E) '' S))
    {B : ℝ} (hb : 1 ≤ B) (hu : ∀ x ∈ S, ∀ (v : E →ₐ[ℚ] ℂ) i, ‖v (x i:E)‖ ≤ B)
    {p : ℕ} (hp : p.Prime)
    (h : (2*B)^(3^(Fintype.card I)*finrank ℚ E) < p) (L : ℕ) :
    ∃ x ∈ span (𝓞 E) S, ∃ z : I → 𝓞 E, y = x + (p:𝓞 E)^L • z := by
  obtain ⟨m,a,b,hs,he⟩ := prime_clear S y hy hb hu hp h L
  have ht : (a:𝓞 E)*m + (b:𝓞 E)*(p:𝓞 E)^L = 1 := by exact_mod_cast he
  refine ⟨_,Submodule.smul_mem _ (a:𝓞 E) hs,(b:𝓞 E) • y,?_⟩
  rw [← mul_smul,← mul_smul,mul_comm ((p:𝓞 E)^L),← add_smul,ht,one_smul]

end
end Erdos137.Scalar.Frame.Clear
