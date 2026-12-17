import UpChebEdgeState
namespace Erdos137.Calibration.Edge
open NumberField Finset Matrix Erdos137.Scalar.Frame Polar Cold
open scoped Classical BigOperators
noncomputable section

variable {K : Type} [Field K] [NumberField K] {G n : ℕ}

theorem pivot_one (q : Fin n → ℕ) (N : ℕ) (hq : ∀ j, q j ≤ N) (j : Fin n) :
    pivotSum (1 : Factor K n) (selectors K q) N j = q j := by
  let I := (1 : Factor K n)
  obtain ⟨T,hT⟩ := chart I isUnit_one (Equiv.refl _)
  change ∀ i, T (Pi.single i (1:K)) = Clear.liftRows (algebraMap (𝓞 K) K) (I i) at hT
  have le (i : Fin n) : (q i:ℝ) ≤ pivotSum I (selectors K q) N i := by
    rw [pivot_sum_eq T I hT]
    apply Nat.cast_le.mpr
    by_cases hz : q i = 0
    · simp [hz]
    have hp : q i - 1 + 1 = q i := by omega
    have ht : q i - 1 < peak (fun k => coefficient T (selectors K q k)) N i := by
      apply (peak_iff _ _ _ (coeff_anti T _ (selectors_anti q)) _).mpr
      refine ⟨by have := hq i; omega,?_⟩
      rw [hp]
      apply (pivot_iff _ _).mpr
      apply Submodule.mem_sup_left
      change T (Pi.single i (1:K)) ∈ fieldSpan (selectors K q (q i))
      rw [hT]
      refine Submodule.subset_span ⟨I i,?_,rfl⟩
      refine ⟨⟨i,le_rfl⟩,?_⟩
      funext a
      simp [I,Pi.single_apply,Matrix.one_apply,eq_comm]
    omega
  exact ((sum_eq_sum_iff_of_le (fun i _ => le i)).mp
    (pivot_total I q isUnit_one N hq).symm j (mem_univ _)).symm

local notation "wd" => (fun _ : Fin G => n)

theorem gamma_one (M : Fin G → Factor K n)
    (S : (K →+* ℂ) → Fin G → Fin n → ℝ) (τ : K →+* ℂ)
    (p : Fin G) (hm : M p = 1) (hs : ∀ j, 0 < S τ p j) (j : Fin n) :
    gamma (m:=wd) M S τ p j = Real.log (S τ p j) := by
  have hr : overC (M p) τ = 1 := by
    rw [hm]
    ext i l
    by_cases h : i = l <;> simp [overC,Matrix.one_apply,h]
  have hl : (1 : Matrix (Fin n) (Fin n) ℂ).IsLowerTriangular :=
    fun _ _ h => Matrix.one_apply_ne h.ne.symm
  have he (i l : Fin n) :
      ((1 : Matrix (Fin n) (Fin n) ℂ) * squareRows (M p) (Equiv.refl _) τ (S τ p)) i l =
        (S τ p i:ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i l := by
    rw [Matrix.one_mul,squareRows,hr,Matrix.mul_diagonal]
    by_cases h : i = l <;> simp [Matrix.one_apply,h]
  have hh := length_eq (m:=wd) M S (σ:=τ) (i:=p) (S τ p) hs
    (Reverse.front_volume 1 _ 1 _ hl (by simp) hs he (by simp))
  simpa only [lengthAt,Real.log_exp] using congrArg Real.log (congrFun hh j)

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.pivot_one
#print axioms Erdos137.Calibration.Edge.gamma_one
