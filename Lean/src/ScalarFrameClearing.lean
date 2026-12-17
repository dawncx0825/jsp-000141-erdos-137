import ScalarFramePolar

/- A bounded denominator for membership in an integral row span.
Each step annihilates one coordinate. Its growth in the dimension
is immaterial for S §7.5, where the alphabet dimension is fixed. -/
namespace Erdos137.Scalar.Frame.Clear
open Finset Submodule
open scoped Classical
noncomputable section
variable {R I E : Type} [CommRing R] [IsDomain R] [Field E]

def liftRows (f : R →+* E) (x : I → R) : I → E := fun i => f (x i)

def kill {A : Type} [CommRing A] (x : I → A) (i : I) : (I → A) →ₗ[A] (I → A) :=
  x i • LinearMap.id - (LinearMap.proj i).smulRight x

theorem kill_apply {A : Type} [CommRing A] (x y : I → A) (i : I) :
    kill x i y = x i • y - y i • x := rfl

omit [IsDomain R] in
theorem kill_map (f : R →+* E) (x y : I → R) (i : I) :
    liftRows f (kill x i y) = kill (liftRows f x) i (liftRows f y) := by
  ext j
  simp [kill_apply,liftRows]

omit [IsDomain R] in
theorem kill_span (f : R →+* E) (S : Set (I → R)) (x y : I → R) (i : I)
    (hy : liftRows f y ∈ span E (liftRows f '' S)) :
    liftRows f (kill x i y) ∈ span E (liftRows f '' (kill x i '' S)) := by
  rw [kill_map]
  have hg := Submodule.mem_map_of_mem (f:=kill (liftRows f x) i) hy
  rw [Submodule.map_span] at hg
  refine Submodule.span_mono ?_ hg
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨_,⟨z,hz,rfl⟩,kill_map f x z i⟩

omit [IsDomain R] in
theorem recover (S : Set (I → R)) (x y : I → R) (i : I) (hx : x ∈ S) (d : R)
    (h : d • kill x i y ∈ span R (kill x i '' S)) :
    (d * x i) • y ∈ span R S := by
  have he : span R (kill x i '' S) ≤ span R S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    rw [kill_apply]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (subset_span hz))
      (Submodule.smul_mem _ _ (subset_span hx))
  have hh := he h
  rw [kill_apply,smul_sub,← mul_smul] at hh
  have ht := Submodule.add_mem _ hh (Submodule.smul_mem _ d
    (Submodule.smul_mem _ (y i) (subset_span hx)))
  rw [sub_add_cancel] at ht
  exact ht

def cost : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, B => cost n (2*B*B)*B

theorem one_cost (n : ℕ) {B : ℝ} (hb : 1 ≤ B) : 1 ≤ cost n B := by
  induction n generalizing B with
  | zero => exact le_rfl
  | succ n ih => exact one_le_mul_of_one_le_of_one_le (ih (by nlinarith)) hb

theorem cost_bound (n : ℕ) {B : ℝ} (hb : 1 ≤ B) : cost n B ≤ (2*B)^(3^n) := by
  induction n generalizing B with
  | zero => simp [cost]; linarith
  | succ n ih =>
    have h := ih (B:=2*B*B) (by nlinarith)
    rw [show 2*(2*B*B) = (2*B)^2 by ring,← pow_mul] at h
    rw [cost,pow_succ (3:ℕ),show 3^n*3 = 2*3^n+3^n by omega,pow_add]
    exact mul_le_mul h (le_trans (show B ≤ 2*B by linarith)
      (le_self_pow₀ (by linarith) (by positivity))) (by linarith) (by positivity)

variable (f : R →+* E) (hf : Function.Injective f)
  {D : Type} (σ : D → R →+* ℂ)

include hf in
theorem bounded (T : Finset I) (S : Set (I → R)) (y : I → R)
    (hy : liftRows f y ∈ span E (liftRows f '' S))
    (hs : ∀ x ∈ S, ∀ i ∉ T, x i = 0)
    {B : ℝ} (hb : 1 ≤ B) (hu : ∀ x ∈ S, ∀ v i, ‖σ v (x i)‖ ≤ B) :
    ∃ d : R, d ≠ 0 ∧ d • y ∈ span R S ∧ ∀ v, ‖σ v d‖ ≤ cost T.card B := by
  induction T using Finset.strongInductionOn generalizing S y B with
  | _ T ih =>
    by_cases h : ∃ x ∈ S, ∃ i, x i ≠ 0
    · obtain ⟨x,hx,i,hi⟩ := h
      have hit : i ∈ T := Classical.byContradiction fun hi' => hi (hs x hx i hi')
      have hs' : ∀ z ∈ kill x i '' S, ∀ j ∉ T.erase i, z j = 0 := by
        rintro _ ⟨z,hz,rfl⟩ j hj
        by_cases he : j = i
        · subst j; simp [kill_apply,mul_comm]
        have hn : j ∉ T := fun hj' => hj (mem_erase.mpr ⟨he,hj'⟩)
        simp [kill_apply,hs _ hx j hn,hs _ hz j hn]
      have hb' : 1 ≤ 2*B*B := by nlinarith
      have hu' : ∀ z ∈ kill x i '' S, ∀ v j, ‖σ v (z j)‖ ≤ 2*B*B := by
        rintro _ ⟨z,hz,rfl⟩ v j
        simp only [kill_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul,norm_mul,show 2*B*B = B*B+B*B by ring]
        exact add_le_add (mul_le_mul (hu _ hx _ _) (hu _ hz _ _) (norm_nonneg _) (by linarith))
          (mul_le_mul (hu _ hz _ _) (hu _ hx _ _) (norm_nonneg _) (by linarith))
      obtain ⟨d,hd,hd',hd''⟩ := ih (T.erase i) (erase_ssubset hit) _ _
        (kill_span f S x y i hy) hs' hb' hu'
      refine ⟨d*x i,mul_ne_zero hd hi,recover S x y i hx d hd',fun v => ?_⟩
      have hn : T.card = (T.erase i).card + 1 := (card_erase_add_one hit).symm
      rw [map_mul,norm_mul,hn,cost]
      exact mul_le_mul (hd'' v) (hu _ hx _ _) (norm_nonneg _) (zero_le_one.trans (one_cost _ hb'))
    push Not at h
    have he : span E (liftRows f '' S) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact show liftRows f x = 0 from funext fun i => by simp [liftRows,h x hx i]
    have hy' : liftRows f y = 0 := he hy
    have hy0 : y = 0 := funext fun i => hf ((congrFun hy' i).trans (map_zero f).symm)
    refine ⟨1,one_ne_zero,by simp [hy0],fun v => ?_⟩
    simpa only [map_one,norm_one] using one_cost T.card hb

end
end Erdos137.Scalar.Frame.Clear
