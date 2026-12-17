import UpChebPolarSimRound
import UpOrthoParameters
namespace Erdos137.Calibration
open Finset NumberField Matrix Filter Real OAI.NumberTheory.Transcendence.Arith
open Erdos137.Scalar.Frame
open scoped Classical
noncomputable section

theorem full_dual_entries {K : Type} [Field K] [NumberField K] {n : ℕ}
    (R M : Matrix (Fin n) (Fin n) (𝓞 K)) {C : ℝ} (hc : 1 ≤ C)
    (σ : K →+* ℂ) (h : ∀ i j, ‖σ ((R*M) i j:K)‖ ≤ C) (i j : Fin (n+n)) :
    ‖σ (dual R M i j:K)‖ ≤ C := by
  obtain ⟨a,rfl⟩ := (dualOrder n).surjective i
  obtain ⟨b,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective j
  have hz : 0 ≤ C := zero_le_one.trans hc
  simp only [dual,submatrix_apply,Equiv.symm_apply_apply,Reverse.complete]
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      simpa only [dual,submatrix_apply,Equiv.symm_apply_apply,Reverse.complete,
        fromBlocks_apply₁₁] using h a b
    | inr b =>
      by_cases hab : a = b <;> simp [one_apply,hab,hc,hz]
  | inr a =>
    cases b with
    | inl b =>
      by_cases hab : a = b <;> simp [one_apply,hab,hc,hz]
    | inr b => simp [hz]

theorem orbit_at_scale {I : Type} [Fintype I] {G : ℝ} {n : ℕ}
    (p : I → ℕ) (hg : 0 ≤ G) (hn : 16*(n:ℝ) ≤ G)
    (hc : (Fintype.card I:ℝ) ≤ G^2*n)
    (hp : ∀ i, (p i:ℝ) ≤ exp (2*(2*G)^3)) :
    ((∏ i, p i : ℕ):ℝ) ≤ exp (G^6) := by
  rw [Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => Nat.cast_nonneg (α:=ℝ) (p i)) (fun i _ => hp i)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,← exp_nat_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hg 3),
    mul_le_mul_of_nonneg_right hn (pow_nonneg hg 5)]

/-- The period prime dominates the elimination cost. Every auxiliary prime
also avoids any positive prefix supported on the prescribed small primes. -/
theorem polar_avoidance (a : ℕ) :
    ∀ᶠ G : ℝ in atTop, ∀ p : Nat.Primes, G^6 < log p.val →
      (2*exp (3*(2*G)^3))^a < (p.val:ℝ) ∧
      ∀ (N k : ℕ), 0 < k → (∀ r ∈ k.primeFactors, r ≤ N) →
      ∀ q : Nat.Primes, N < q.val → (q.val:ℝ) ≤ exp (2*(2*G)^3) →
      p.val.Coprime q.val ∧ k.Coprime q.val := by
  filter_upwards [(tendsto_pow_atTop (α:=ℝ) (by decide : 3 ≠ 0)).eventually
    (eventually_ge_atTop (25*(a:ℝ)+16))] with G hg p hp
  change 25*(a:ℝ)+16 ≤ G^3 at hg
  have ha : 0 ≤ (a:ℝ) := Nat.cast_nonneg _
  have hg' : 1 ≤ G^3 := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hg (by linarith : 0 ≤ G^3)
  have h₂ := mul_le_mul_of_nonneg_left hg' ha
  have hl : exp (G^6) < p.val :=
    (exp_lt_exp.mpr hp).trans_eq (exp_log (Nat.cast_pos.mpr p.property.pos))
  constructor
  · have h : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right h (exp_pos _).le) a) ?_
    rw [← exp_add,← exp_nat_mul]
    exact lt_of_le_of_lt (exp_le_exp.mpr (by linarith only [h₁,h₂,hg'])) hl
  intro N k hk hf q hq hu
  have hlt : (q.val:ℝ) < p.val :=
    lt_of_le_of_lt (hu.trans (exp_le_exp.mpr
      (by linarith only [h₁,mul_nonneg ha (by linarith : 0 ≤ G^3)]))) hl
  have hne : q.val < p.val := by exact_mod_cast hlt
  refine ⟨(Nat.coprime_primes p.property q.property).mpr (ne_of_gt hne),?_⟩
  apply Nat.Coprime.symm
  refine q.property.coprime_iff_not_dvd.mpr fun hd => ?_
  exact hq.not_ge (hf q.val (q.property.mem_primeFactors hd hk.ne'))

theorem round_at_scale (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (n N : ℕ) (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ G : ℝ in atTop, ∀ (ι : Type) [Fintype ι], (Fintype.card ι:ℝ) ≤ G^2 →
      ∃ ρ : ι × Fin n → FinPlace K, Function.Injective (fun i => (ρ i).resPrime.val) ∧
      (∀ i, (ρ i).e = 1) ∧ (∀ i, (ρ i).f = 1) ∧
      (∀ i, N < (ρ i).resPrime.val ∧ ((ρ i).resPrime.val:ℝ) ≤ exp (2*(2*G)^3)) ∧
      ((orbitMod ρ:ℕ):ℝ) ≤ exp (G^6) ∧
      ∀ (S : (K →+* ℂ) → Fin n → ℝ),
      (∀ σ i, S σ i ∈ Set.Icc (exp (-(G^2))) C) → (∀ σ, S (star σ) = S σ) →
      ∀ M : ι → Matrix (Fin n) (Fin n) (𝓞 K),
      (∀ s, IsUnit (M s)) → (∀ s (σ : K →ₐ[ℚ] ℂ) i j, ‖σ (M s i j:K)‖ ≤ C*exp (G^2)) →
      ∃ R : ι → Matrix (Fin n) (Fin n) (𝓞 K),
        (∀ s, (R s).IsLowerTriangular) ∧ (∀ s i, R s i i = (ρ (s,i)).resPrime.val) ∧
        (∀ s, (R s).det ≠ 0) ∧ (∀ s, IsUnit (dual (R s) (M s))) ∧
        (∀ s i (σ : K →+* ℂ) j, ‖σ ((R s*M s) i j:K)‖ ≤ exp (3*(2*G)^3)) ∧
        (∀ s i (σ : K →+* ℂ) j, ‖σ (dual (R s) (M s) i j:K)‖ ≤ exp (G^4)) ∧
        ∀ s (H B : ℝ) (h : Fin n → ℝ), h ∈ orderedBox n H →
        ∀ J : Fin (n+n) → ℝ, (∀ i, 0 ≤ J i) →
        mainBill (opposite h H) (rowRate (dual (R s) (M s)) (fun σ => doubled (S σ)) B) J ≤
          rearBill H h (rowRate (M s) S B) (residueRate ρ s) +
            n*(H*(Module.finrank ℚ K*δ)) := by
  have ht : Tendsto (fun G : ℝ => 2*G) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (simultaneous_round K n N hd),
    polar_parameters C n,eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (16*(n:ℝ))] with G hg ha hG hn
  intro ι _ hi
  obtain ⟨hc,hm,hu,hl,hs⟩ := ha
  have hi' : (Fintype.card (ι × Fin n):ℝ) ≤ G^2*n := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)
  obtain ⟨ρ,hinj,he,hf,hp,hr⟩ := hg ι (hi'.trans hc)
  refine ⟨ρ,hinj,he,hf,hp,orbit_at_scale (fun i => (ρ i).resPrime.val)
    hG hn hi' (fun i => (hp i).2),?_⟩
  intro S hS hs' M hM hentry
  obtain ⟨R,htri,hq,hdet,hunit,hmat,hbill⟩ := hr S
    (fun σ i => ⟨hl.trans (hS σ i).1, (hS σ i).2.trans hs⟩) hs' M hM
    (fun s σ i j => (hentry s σ i j).trans hm)
  refine ⟨R,htri,hq,hdet,hunit,hmat,?_,hbill⟩
  intro s i σ j
  exact full_dual_entries (R s) (M s) (Real.one_le_exp (by positivity : 0 ≤ G^4)) σ
    (fun a b => (hmat s a σ b).trans hu) i j

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.full_dual_entries
#print axioms Erdos137.Calibration.orbit_at_scale
#print axioms Erdos137.Calibration.polar_avoidance
#print axioms Erdos137.Calibration.round_at_scale
