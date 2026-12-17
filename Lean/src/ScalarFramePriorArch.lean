import ScalarFramePriorMarkerCost
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Real Profile
variable {W : World L.series} {z : W.Val (fun _ => X)} {J : Sector}
  {x a : X → 𝓞 K} {D : Band} {t : ℝ}

open Shadow
variable {ι : Type} [Fintype ι] {ix : ι → Type} [∀ j, Fintype (ix j)]
namespace Alphabet
variable (s : ∀ j, Step v (ix j)) (S : ι → Sector)
  (f : ι → X → 𝓞 K) (h : ∀ j, A.Typed (S j) (f j))
  (C : Tiles s κ t)
  {U : Type} [Fintype U] (j : U → ι) (g : U → Gal(K/ℚ)) (bands : U → Band)
  (top : U → ℝ)


variable {Q P R : Type} [Fintype Q] [Fintype R] {n : ℕ}
    (p : Q → P → Fin n → ι)
    {e c c' ε ht : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    {d : ℕ} {T : Finset P} {H : Q → ℝ}
    (m : P → 𝓞 K) (r : R → Query K (Q → Vec K n) J)




omit [Fintype ι] in
theorem archive_le (D₀ : Band) (hd : ∀ i, D₀.len ≤ (bands i).len)
    {W M : ℝ} (hM : 0 < M) (hm : ∀ i, M ≤ (bands i).lo) (hw : 0 ≤ W)
    (hb : ∀ i (σ : K →+* ℂ) (y : X), ‖σ (f (j i) y)‖ ≤ exp W) :
    (Track.archive (tracks s S f h j g bands top)).fee ≤
      (∑ i, (S (j i)).mass) * (1/M * (|WindowPrice.psi (D₀.lo / D₀.hi)| + W + log 2 / 2)) := by
  rw [Track.archive,map_sum,Finset.sum_mul]
  refine sum_le_sum fun i _ => mark_fee ((h (j i)).post (fun x => g i • x)) _ _ _
    (hd i) hM (hm i) hw fun σ y => ?_
  exact hb i (σ.comp (g i : K →+* K)) y
end Alphabet

variable {Z : Type} [Fintype Z] (b₀ : Module.Basis Z ℤ (𝓞 K))

omit [NumberField K] in
theorem inside_arch {x : 𝓞 K} {W : ℝ} (hw : Within b₀ W x)
    (σ : K →+* ℂ) :
    ‖σ x‖ ≤ exp W * ∑ i, ‖σ (b₀ i)‖ := by
  let f := σ.comp (algebraMap (𝓞 K) K)
  change ‖f x‖ ≤ exp W * ∑ i, ‖f (b₀ i)‖
  conv_lhs => rw [Shadow.reconstruct b₀ x,map_sum]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [zsmul_eq_mul,map_mul,map_intCast,norm_mul,Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)

variable {U : Type} [Fintype U] (e : Step v U)
theorem Step.lift_within (d : e.Digit) :
    Within (RingOfIntegers.basis K) (log v.resPrime.val) (e.lift d) := by
  intro i
  obtain ⟨h₁,h₂⟩ := e.lift_bound d i
  have hp : 0 < (v.resPrime.val:ℝ) := by exact_mod_cast v.resPrime.property.pos
  rw [exp_log hp,abs_of_nonneg (by exact_mod_cast h₁)]
  exact_mod_cast h₂.le

theorem Step.arch {D W : ℝ} (σ : K →+* ℂ) {x : 𝓞 K}
    (hx : ‖σ x‖ ≤ exp W) (hπ : ‖σ e.factor‖ ≤ exp D)
    (d : e.Digit) :
    ‖σ (e.put x d)‖ ≤ exp (D+W) +
      v.resPrime.val * ∑ i, ‖σ ((RingOfIntegers.basis K) i)‖ := by
  have hd := inside_arch _ (e.lift_within d) σ
  rw [exp_log (show 0 < (v.resPrime.val:ℝ) by exact_mod_cast v.resPrime.property.pos)] at hd
  rw [Step.put,exp_add]
  change ‖σ ((algebraMap (𝓞 K) K) (e.factor*x + e.lift d))‖ ≤ _
  rw [map_add,map_mul,map_add,map_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_mul _ _).le.trans
    (mul_le_mul hπ hx (norm_nonneg _) (exp_pos _).le)) hd)

end
end Erdos137.Scalar.Frame.Cold.Prior
