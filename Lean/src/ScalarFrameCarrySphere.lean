import ScalarFrameCarryShort
/- Uses OpenAI's OAI.NumberTheory.Beal.Width.exists_sphere_block. The rescaling
   and product argument follow Width.Shape, now for a simultaneous systematic
   projection with arbitrary small rational share, not a single residue field. -/
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

namespace Shear
open OAI.NumberTheory.Beal.Width Real

variable {B L R C t : ℝ}
structure Samples (K : Type) [Field K] [NumberField K] (n : ℕ) (B L R C t : ℝ) where
  X : Type
  [finite : Fintype X]
  f : X ↪ Vec K n
  size : L * (t^Module.finrank ℚ K)^n ≤ Fintype.card X
  small : ∀ x i (σ : K →+* ℂ), ‖σ (f x i)‖ ≤ C*t
  power : ∀ x, Width.power B (f x) ≤ (t*R)^2

attribute [instance] Samples.finite

theorem Samples.repeat (s : Samples K n B L R C t) (hL : 1 ≤ L) (ht : 0 ≤ t)
    {m : ℕ} (hm : 0 < m) : Nonempty (Samples K (m*n) B L R C t) := by
  let e : Fin (m*n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let f (z : Fin m → s.X) (i : Fin (m*n)) := s.f (z (e i).1) (e i).2
  have hi : Function.Injective f := by
    intro x y h
    apply funext; intro j
    apply s.f.injective
    apply funext; intro i
    simpa [f] using congrFun h (e.symm (j,i))
  refine ⟨⟨Fin m → s.X,⟨f,hi⟩,?_,fun z i => s.small _ _,?_⟩⟩
  · rw [mul_comm m n,pow_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    have h : 0 ≤ L := zero_le_one.trans hL
    refine (mul_le_mul_of_nonneg_right (le_self_pow₀ hL hm.ne') (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) s.size _
  intro z
  let _ : NeZero m := ⟨hm.ne'⟩
  calc
    _ = 𝔼 i, Width.power B (s.f (z i)) := by
      unfold Width.power
      rw [← Finset.expect_product' (ι := Fin m),Finset.univ_product_univ]
      exact Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ ≤ _ := Finset.expect_le Finset.univ_nonempty (fun i _ => s.power _)

theorem bounded {x : Vec K n} (hR : 0 ≤ R) (h : ms x ≤ R^2)
    (j : Fin n) (σ : K →+* ℂ) :
    ‖σ (x j)‖ ≤ R * √((n:ℝ)*Module.finrank ℚ K) := by
  have hn := j.pos
  have he : 0 < Module.finrank ℚ K := Module.finrank_pos
  rw [ms_eq_sum,div_le_iff₀ (by positivity)] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  exact le_trans ((Finset.single_le_sum (f := fun τ : K →+* ℂ => ‖τ (x j)‖^2)
    (fun _ _ => _root_.sq_nonneg _) (mem_univ σ)).trans (Finset.single_le_sum
      (f := fun i => ∑ τ : K →+* ℂ, ‖τ (x i)‖^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => _root_.sq_nonneg _) (mem_univ j))) h

theorem margin [NeZero n] {x : Vec K n} (hB : 0 ≤ B)
    (h : ∀ i (σ : K →+* ℂ), ‖σ (x i)‖ ≤ C) :
    Width.power B x ≤ ms x + (1+B^2+2*C*B) := by
  calc
    _ ≤ 𝔼 i, 𝔼 σ : K →+* ℂ, (‖σ (x i)‖^2+(1+B^2+2*C*B)) := by
      refine Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun σ _ => ?_
      change 1 + (‖σ (x i)‖+B)^2 ≤ _
      linarith only [mul_le_mul_of_nonneg_right (h i σ) hB]
    _ = _ := by
      rw [Finset.expect_congr rfl (fun _ _ => Finset.expect_add_distrib ..),
        Finset.expect_add_distrib,Fintype.expect_const,Fintype.expect_const]
      rfl

theorem sphere (K : Type) [Field K] [NumberField K] (hB : 0 ≤ B) (hL : 1 ≤ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ∀ m : ℕ, 0 < m → Nonempty (Samples K (m*k) B L (exp (sphereTerm K+ε)) C t) := by
  obtain ⟨k,hk,hk'⟩ := exists_sphere_block K (half_pos hε) (zero_le_one.trans hL)
  let A := exp (sphereTerm K + ε/2)
  let W := exp (sphereTerm K + ε)
  let C := A * √(((2*k:ℕ):ℝ)*Module.finrank ℚ K)
  have he : 0 < Module.finrank ℚ K := Module.finrank_pos
  have ha : 0 < A := exp_pos _
  have hx : A < W := exp_lt_exp.mpr (by linarith)
  have hp := sub_pos.mpr (pow_lt_pow_left₀ hx ha.le two_ne_zero)
  have hc : 0 < C := by unfold C;positivity
  refine ⟨2*k,by positivity,C,hc,?_⟩
  filter_upwards [hk',eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((1+B^2+2*C*B)/(W^2-A^2))] with t hs ht ht'
  obtain ⟨S,hS,hm⟩ := hs
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hv : (t*A)^2 + (1+B^2+2*(C*t)*B) ≤ (t*W)^2 := by
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp ht') ht₀,
      le_mul_of_one_le_left (show 0 ≤ 1+B^2 by positivity) ht]
  have hsmall (x : ↥S) (i : Fin (2*k)) (σ : K →+* ℂ) : ‖σ (x.val i)‖ ≤ C*t :=
    (bounded (mul_nonneg ht₀ ha.le) (hm _ x.property) i σ).trans_eq (by unfold C;ring)
  let _ : NeZero (2*k) := ⟨by positivity⟩
  let P : Samples K (2*k) B L W C t :=
    { X := ↥S
      f := Function.Embedding.subtype _
      size := by
        rw [Fintype.card_coe,← pow_mul,← mul_assoc,mul_comm (Module.finrank ℚ K) 2,pow_mul]
        exact hS.le
      small := hsmall
      power := fun x => (margin hB (hsmall x)).trans
        ((add_le_add_left (hm _ x.property) _).trans hv) }
  exact fun m h => P.repeat hL ht₀ h

end Shear

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry

namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

namespace Shear
open OAI.NumberTheory.Beal.Width Real
variable {B L R C t : ℝ} {m : ℕ} (hm : m ≤ n)

def pad (x : Vec K m) (i : Fin n) : 𝓞 K :=
  if h : i.val < m then x ⟨i.val,h⟩ else 0

omit [NumberField K] in
theorem pad_cast (x : Vec K m) (i : Fin m) : pad (n:=n) x (i.castLE hm) = x i := by
  simp [pad,i.isLt]

omit [NumberField K] in
include hm in
theorem pad_inj : Function.Injective (pad (K:=K) (m:=m) (n:=n)) := by
  intro x y h
  apply funext; intro i
  exact (pad_cast hm x i).symm.trans ((congrFun h (i.castLE hm)).trans (pad_cast hm y i))

omit [NumberField K] in
theorem pad_out {i : Fin n} (hi : i ∉ univ.image (Fin.castLE hm)) (x : Vec K m) :
    pad x i = 0 := by
  unfold pad
  split
  · rename_i h
    exact False.elim (hi (mem_image.mpr ⟨⟨i.val,h⟩,mem_univ _,rfl⟩))
  · rfl

include hm in
theorem pad_mean (hm₀ : 0 < m) {x : Vec K m}
    (g : 𝓞 K → ℝ) (h₀ : g 0 ≤ R) (h : 𝔼 i, g (x i) ≤ R) :
    𝔼 i : Fin n, g (pad x i) ≤ R := by
  have hn₀ := lt_of_lt_of_le hm₀ hm
  have hi : Function.Injective (Fin.castLE hm) := fun _ _ h => Fin.ext (congrArg (fun i : Fin n => i.val) h)
  have ha : ∑ i : Fin n, (g (pad x i)-R) ≤ ∑ i : Fin m, (g (x i)-R) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonpos
      (Finset.subset_univ (univ.image (Fin.castLE hm))) (fun i _ h => ?_)) ?_
    · rw [pad_out hm h]
      exact sub_nonpos.mpr h₀
    · rw [Finset.sum_image hi.injOn]
      simp only [pad_cast hm,le_refl]
  simp only [sum_sub_distrib,sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ha
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fin,div_le_iff₀
    (show 0 < (m:ℝ) by positivity),div_le_iff₀ (show 0 < (n:ℝ) by positivity)] at h ⊢
  linarith only [ha,h]

include hm in
theorem pad_power (hm₀ : 0 < m) {x : Vec K m}
    (h₀ : 1+B^2 ≤ R) (h : Width.power B x ≤ R) :
    Width.power B (pad (n:=n) x) ≤ R := by
  exact pad_mean hm hm₀ (fun a => 𝔼 σ : K →+* ℂ, (1+(‖embO σ a‖+B)^2))
    (by simpa using h₀) h


include hm in
theorem Samples.assemble (s : Samples K m B L R C t) {p d : ℕ}
    [Fintype (ModO K p)] (hp : p.Prime) (hd : d ≤ n) (hm₀ : 0 < m)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (ht : 0 < t)
    (h₀ : 1+B^2 ≤ (t*R)^2) (hL : 2 < L)
    (hs : (2*(C*t))^Module.finrank ℚ K < (p:ℝ))
    (he : t^m = (p:ℝ)^d) :
    ∃ (U : Fin d → Fin n → ModO K p) (a : (Fin d → ModO K p) → Vec K n),
      Exposes hd (lift U) a ∧ (∀ z j (σ : K →+* ℂ), ‖σ (a z j)‖ ≤ 2*(C*t)) ∧
      (𝔼 z, Width.power B (a z)) ≤ (1+3*L⁻¹)*(t*R)^2 := by
  have hL₀ : 0 < L := by linarith
  have hs' := s.size
  rw [pow_right_comm t,he,pow_right_comm (p:ℝ)] at hs'
  have hcard : 0 < (Fintype.card s.X : ℝ) :=
    lt_of_lt_of_le (by have := hp.pos;positivity) hs'
  let _ : Nonempty s.X := Fintype.card_pos_iff.mp (by exact_mod_cast hcard)
  refine power_top (r:=C*t) (η:=L⁻¹) (R:=t*R) hd hp ((pad (n:=n)) ∘ s.f) ((pad_inj hm).comp s.f.injective)
    ?_ hs ?_ ?_ hB (mul_nonneg hC ht.le)
    (fun x => pad_power hm hm₀ h₀ (s.power x))
  · intro x j σ
    simp only [Function.comp_apply,pad]
    split
    · exact s.small _ _ _
    · simpa using (mul_nonneg hC ht.le)
  · rw [div_le_iff₀ hcard,← div_eq_inv_mul,le_div_iff₀ hL₀,mul_comm]
    exact hs'
  · rw [← one_div]
    exact one_div_lt_one_div_of_lt two_pos hL

theorem rep_bound {H : ℕ} [NeZero H] (x : ModO K H) (σ : K →+* ℂ) :
    ‖embO σ (ModO.rep (RingOfIntegers.basis K) x)‖ ≤
      H * ∑ i, ‖σ ((RingOfIntegers.basis K) i)‖ := by
  have hw : Within (RingOfIntegers.basis K) (log H) (ModO.rep (RingOfIntegers.basis K) x) := by
    intro j
    obtain ⟨h₁,h₂⟩ := ModO.rep_bound (RingOfIntegers.basis K) x j
    rw [Real.exp_log (by exact_mod_cast NeZero.pos H),abs_of_nonneg (by exact_mod_cast h₁)]
    exact_mod_cast h₂.le
  have h := inside_arch _ hw σ
  rw [Real.exp_log (by exact_mod_cast NeZero.pos H)] at h
  exact h

variable {H p d : ℕ} [NeZero H] (s : (Fin d → ModO K p) → Vec K n)

theorem merged_norm (hB : ∀ σ : K →+* ℂ, (∑ i, ‖σ ((RingOfIntegers.basis K) i)‖) ≤ B)
    (x : (Fin n → ModO K H) × (Fin d → ModO K p)) (i : Fin n) (σ : K →+* ℂ) :
    ‖embO σ (merge s x i)‖ ≤ H*(‖embO σ (s x.2 i)‖ + B) := by
  simp only [merge,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,map_natCast]
  rw [add_comm (‖_‖) B,mul_add]
  refine (norm_add_le ..).trans (add_le_add
     ((rep_bound _ σ).trans (mul_le_mul_of_nonneg_left (hB σ) (by positivity))) ?_)
  rw [norm_mul,Complex.norm_natCast]

theorem merged_power [Fintype (ModO K H)] [Fintype (ModO K p)]
    (hB : ∀ σ : K →+* ℂ, (∑ i, ‖σ ((RingOfIntegers.basis K) i)‖) ≤ B) :
    (𝔼 x : (Fin n → ModO K H) × (Fin d → ModO K p), ms (merge s x)) ≤
      (H:ℝ)^2 * (𝔼 z, Width.power B (s z)) := by
  rw [Finset.mul_expect]
  calc
    _ ≤ 𝔼 x : (Fin n → ModO K H) × (Fin d → ModO K p),
          ((H:ℝ)^2 * Width.power B (s x.2)) := by
      refine Finset.expect_le_expect fun x _ => ?_
      simp only [ms,Width.power,Finset.mul_expect]
      refine Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun σ _ => ?_
      have h := pow_le_pow_left₀ (norm_nonneg _) (merged_norm s hB x i σ) 2
      rw [mul_pow] at h
      exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (by positivity))
    _ = _ := by rw [← Finset.univ_product_univ,Finset.expect_product];simp

end Shear

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
