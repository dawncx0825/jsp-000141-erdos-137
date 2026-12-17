import ScalarFrameCarryLocal
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

namespace Local
open IsLocalRing
variable {K : Type} [Field K] [NumberField K]
variable {I : Type} [Fintype I] (v : I → FinPlace K)

theorem simultaneous (hv : Function.Injective v) (N : I → ℕ) (y : I → 𝓞 K) :
    ∃ x : 𝓞 K, ∀ i, x - y i ∈ (v i).asIdeal ^ N i := by
  let P := fun i => (v i).asIdeal ^ N i
  have h : Pairwise (fun i j => IsCoprime (P i) (P j)) := by
    intro i j hij
    exact (Ideal.isCoprime_of_isMaximal (show (v i).asIdeal ≠ (v j).asIdeal from
      fun he => hij (hv (IsDedekindDomain.HeightOneSpectrum.ext he)))).pow
  obtain ⟨x,hx⟩ := Ideal.pi_quotient_surjective (I:=P) h
    (fun i => Ideal.Quotient.mk (P i) (y i))
  exact ⟨x,fun i => Ideal.Quotient.eq.mp (hx i)⟩

theorem shared (hv : Function.Injective v) :
    ∃ δ : 𝓞 K, ∀ i, δ ∈ (v i).asIdeal ∧ δ ∉ (v i).asIdeal ^ 2 := by
  have hd (i : I) : ∃ y, y ∈ (v i).asIdeal ∧ y ∉ (v i).asIdeal ^ 2 := by
    simpa using Ideal.exists_mem_pow_notMem_pow_succ (v i).asIdeal
      (v i).ne_bot (v i).isPrime.ne_top 1
  choose y hy hy' using hd
  obtain ⟨x,hx⟩ := simultaneous v hv (fun _ => 2) y
  refine ⟨x,fun i => ?_⟩
  have hm : x - y i ∈ (v i).asIdeal := Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0) (hx i)
  exact ⟨((v i).asIdeal.sub_mem_iff_left (hy i)).mp hm,fun he =>
    hy' i ((((v i).asIdeal ^ 2).sub_mem_iff_right he).mp (hx i))⟩

theorem shared_small (hv : Function.Injective v) (m : ℕ) [NeZero m]
    (hm : ∀ i, (v i).resPrime.val^2 ∣ m) :
    ∃ δ : 𝓞 K, Within (RingOfIntegers.basis K) (log m) δ ∧
      ∀ i, δ ∈ (v i).asIdeal ∧ δ ∉ (v i).asIdeal ^ 2 := by
  obtain ⟨x,hx⟩ := shared v hv
  let δ := ModO.rep (RingOfIntegers.basis K) (modO m x)
  have h : (m : 𝓞 K) ∣ δ-x := by rw [← modO_eq_zero,map_sub,ModO.modO_rep,sub_self]
  refine ⟨δ,?_,fun i => ?_⟩
  · intro j
    obtain ⟨h₁,h₂⟩ := ModO.rep_bound (RingOfIntegers.basis K) (modO m x) j
    unfold δ
    rw [Real.exp_log (by exact_mod_cast NeZero.pos m),abs_of_nonneg (by exact_mod_cast h₁)]
    exact_mod_cast h₂.le
  have h₂ : δ - x ∈ (v i).asIdeal ^ 2 := by
    have hd : ((v i).resPrime.val : 𝓞 K)^2 ∣ δ-x :=
      dvd_trans (by simpa using map_dvd (Nat.castRingHom (𝓞 K)) (hm i) : ((v i).resPrime.val : 𝓞 K)^2 ∣ (m:𝓞 K)) h
    obtain ⟨z,hz⟩ := hd
    rw [hz]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (v i).resPrime_mem _)
  have h₁ : δ - x ∈ (v i).asIdeal := Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0) h₂
  exact ⟨((v i).asIdeal.sub_mem_iff_left (hx i).1).mp h₁,fun he =>
    (hx i).2 ((((v i).asIdeal ^ 2).sub_mem_iff_right he).mp h₂)⟩
end Local

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
