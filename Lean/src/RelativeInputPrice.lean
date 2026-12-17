/-
Relative flag coordinates and local price for a concrete quadratic Input.
The determinant computation follows OpenAI math d8a83e95 Spectral/Basic.lean,
Apache License 2.0.
-/
import RelativeJetLaws
import RelativePrice

noncomputable section
set_option autoImplicit false
namespace Erdos364.Relative
open NumberField Real OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Jets Filter

variable {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]

namespace Flag
variable (f : Flag R)
def hotVal (x : Fin 2 → 𝓞 K) : 𝓞 K :=
  x 0*f.rowB K 1 - x 1*f.rowB K 0

def coldVal (x : Fin 2 → 𝓞 K) : 𝓞 K :=
  f.rowA K 0*x 1 - f.rowA K 1*x 0

omit [NumberField K] in
theorem coords (x : Fin 2 → 𝓞 K) (i : Fin 2) :
    x i = f.hotVal x * f.rowA K i + f.coldVal x * f.rowB K i := by
  have hd : f.rowA K 0*f.rowB K 1 - f.rowA K 1*f.rowB K 0 = 1 := by
    unfold rowA rowB
    rw [← map_mul,← map_mul,← map_sub,← Matrix.det_fin_two,f.det,map_one]
  unfold hotVal coldVal
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · linear_combination -x 0 * hd
  · linear_combination -x 1 * hd

omit [NumberField K] in
@[simp] theorem coe_hot (x : Fin 2 → 𝓞 K) :
    (f.hotVal x : K) = f.pivot (fun i => (x i : K)) := by
  change algebraMap (𝓞 K) K (f.hotVal x) = _
  rw [hotVal,map_sub,map_mul,map_mul] <;> rfl

omit [NumberField K] in
@[simp] theorem coe_cold (x : Fin 2 → 𝓞 K) :
    (f.coldVal x : K) = f.cross (fun i => (x i : K)) := by
  change algebraMap (𝓞 K) K (f.coldVal x) = _
  rw [coldVal,map_sub,map_mul,map_mul] <;> rfl

private lemma vmul (v : FinPlace K) (x y : 𝓞 K) :
    v.abv (↑(x*y) : K) ≤ v.abv x := by
  change v.abv (algebraMap (𝓞 K) K (x*y)) ≤ _
  rw [map_mul,map_mul]
  exact mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one y)

theorem abv_pivot (v : FinPlace K) (x : Fin 2 → 𝓞 K) {r : 𝓞 R}
    (h : f.Fits r v (fun i => (x i : K))) :
    v.abv (f.hotVal x) = max (v.abv (x 0)) (v.abv (x 1)) := by
  have hm : v.abv (f.coldVal x) ≤ v.abv (f.hotVal x) := by
    have hv := h.2.1.trans (exp_le_one_iff.mpr (neg_nonpos.mpr f.c_nonneg))
    rw [slope,map_div₀,div_le_one (v.abv.pos h.1)] at hv
    rw [coe_hot,coe_cold] <;> exact hv
  refine le_antisymm ?_ (max_le ?_ ?_)
  · change v.abv (algebraMap (𝓞 K) K (f.hotVal x)) ≤ _
    rw [hotVal,map_sub,sub_eq_add_neg]
    apply (v.isNonarchimedean _ _).trans
    rw [v.abv.map_neg]
    exact max_le_max (vmul v _ _) (vmul v _ _)
  all_goals
    change v.abv (algebraMap (𝓞 K) K (x _)) ≤ _
    rw [f.coords x _,map_add]
    exact (v.isNonarchimedean _ _).trans (max_le (vmul v _ _) ((vmul v _ _).trans hm))
end Flag

variable [FiniteDimensional R K] [IsGalois R K]
namespace Input
variable (s : Input R K) (v : FinPlace K)
def slotHot (t : Gal(K/R)) : 𝓞 K :=
  RingOfIntegers.mapRingHom t.toRingEquiv.toRingHom ((s.flag v).hotVal s.x)
def slotCold (t : Gal(K/R)) : 𝓞 K :=
  RingOfIntegers.mapRingHom t.toRingEquiv.toRingHom ((s.flag v).coldVal s.x)

omit [FiniteDimensional R K] [IsGalois R K] in
theorem slot_coords (t : Gal(K/R)) (i : Fin 2) :
    s.L (s.slot t) i = s.slotHot v t * (s.flag v).rowA K i +
      s.slotCold v t * (s.flag v).rowB K i := by
  apply (IsFractionRing.injective (𝓞 K) K)
  rw [map_add,map_mul,map_mul]
  change (s.L (s.slot t) i : K) = t ↑((s.flag v).hotVal s.x) * (s.flag v).α K i +
    t ↑((s.flag v).coldVal s.x) * (s.flag v).β K i
  rw [s.slot_eq,Flag.α,Flag.β,← t.commutes ((s.flag v).mat 0 i : R),
    ← t.commutes ((s.flag v).mat 1 i : R),← map_mul,← map_mul,← map_add]
  apply congrArg t
  change algebraMap (𝓞 K) K (s.x i) = _
  rw [(s.flag v).coords s.x i,map_add,map_mul,map_mul] <;> rfl

theorem initial_place :
    (PPlace.ofHom v.resPrime (emb v 1)).val = v := by
  have he : PPlace.ofHom v.resPrime (emb v 1) = ⟨v,rfl⟩ :=
    (PPlace.ofHom_eq_iff ..).mpr (fun x => by simp [emb_norm])
  exact congrArg Subtype.val he

theorem priced [IsGalois ℚ K] {P : Prism v.resPrime R} {Q : Prism v.resPrime K}
    (C : Along (algebraMap R K) P Q) (W : ∀ t : K →+* K, Nonempty (Along t Q Q))
    {A : ℝ} (hA : (s.flag v).w / 2 ≤ A) (D : Band) (m : ℕ) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime,
      Priced Q (fiber (algebraMap R K) ((emb v 1).comp (algebraMap R K)))
        (lifted (emb v 1) ((s.flag v).hotVal s.x))
        (lifted (emb v 1) ((s.flag v).coldVal s.x)) (s.flag v).scalar
        (s.δ v) b A U D m := by
  let u := (s.flag v).hotVal s.x
  let w := (s.flag v).coldVal s.x
  let z := fun i => (s.x i : K)
  have h := s.fits v
  have hu : emb v 1 u ≠ 0 := (map_ne_zero_iff _ (emb v 1).injective).mpr
    (by unfold u; rw [Flag.coe_hot] <;> exact h.1)
  have hδ : s.δ v = -log ‖emb v 1 u‖ := by
    rw [δ,emb_norm,inv_one,AlgEquiv.one_apply,(s.flag v).abv_pivot v s.x h]
  have hx : emb v 1 w / emb v 1 u = emb v 1 ((s.flag v).slope z) := by
    rw [← map_div₀]
    unfold w u
    rw [Flag.coe_cold,Flag.coe_hot] <;> rfl
  rw [hδ]
  refine row_priced C W s.hr s.hF (emb v 1) u w hu (s.flag v).scalar ?_ ?_ hA D m
  · rw [hx,emb_norm,inv_one,AlgEquiv.one_apply]
    exact h.2.1
  · rw [hx]
    exact h.2.2 _ (initial_place v)

end Input
end Erdos364.Relative
