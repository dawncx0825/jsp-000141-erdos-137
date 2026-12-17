import PriceScalarTilt
import PriceDense
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Frame L P b) (I : Sector)
  {α β : Type} [Fintype α] [Fintype β]
  (V : α → Actual E) (r : ℕ) (X t : ℝ)
  (F : α → Form (b.alphabet E) β) (D : Band) (τ : α → ℝ)

include hm hg hu in
theorem scalar_strip (i : α) (hs : r ≤ b.shifts)
    (hj : ∀ j, 2*marks v r X t (V i) j ≤ b.n)
    (hb : D.hi * τ i ≤ b.energy) {d : ℝ} (hd : 0 ≤ d) (ht : d ≤ τ i)
    (hch : chargeAt hζ X (V i) v r t ≤ D.lo * (τ i - d)) :
    let J := assembled T I (activeSet (marks v r X t (V i))) (realSlot v)
      (marks v r X t (V i)) (Strip.rect b D (τ i))
    J.defect (T.F I (Strip.rect b D d)) ≤
      (∑ j, (marks v r X t (V i) j:ℝ)) * (D.len*τ i) -
        D.width*(chargeAt hζ X (V i) v r t + (∑ j, (marks v r X t (V i) j:ℝ))*(D.lo*d)) := by
  intro J
  let m := ∑ j, (marks v r X t (V i) j:ℝ)
  let c := chargeAt hζ X (V i) v r t
  refine dense_bound v P (mul_nonneg D.pos.le hd)
    (fun x => m * (D.len*τ i) - D.width*(c+m*x)) (by fun_prop) ?_
  intro x hx hn hw
  have hf := Strip.rect_flat hd ((mul_le_mul_of_nonneg_left ht D.hi_pos.le).trans hb)
  have hg' := Strip.rect_flat (hd.trans ht) hb
  have hlo : (Strip.rect b D d).High D (P.w (0,emb v 1) x) := by
    refine ⟨hf.onBand,fun y hy => ?_⟩
    rw [hf.of_mem hy]
    exact hw.trans (mul_le_mul_of_nonneg_right hy.1 hd)
  have hhi : (Strip.rect b D (τ i)).High D (c + P.w (0,emb v 1) x) := by
    refine ⟨hg'.onBand,fun y hy => ?_⟩
    rw [hg'.of_mem hy]
    unfold c
    linarith only [hch,hw,mul_le_mul_of_nonneg_right hy.1 (hd.trans ht)]
  have hle : Strip.rect b D d ≤ Strip.rect b D (τ i) :=
    (flat_tilt hf hg' (le_refl 0) (mul_nonneg D.pos.le (sub_nonneg.mpr ht))).trans (Strip.tilt_le _ _)
  have h₀ : (Strip.rect b D (τ i)).High D (P.w (0,emb v 1) x) :=
    ⟨hg'.onBand,fun y hy => (hlo.2 y hy).trans (mul_le_mul_of_nonneg_left
      (hle y) (D.mem_pos hy).le)⟩
  refine (single_defect T I _ _ _ x _ hx hn hlo hle hg'.onBand).trans_eq ?_
  rw [charge_cap I hζ hm hg hu v T X t (V i) hs hj (hhi.tilt (P.w_nonneg ..))]
  have ha := Strip.area_sub_tilt_eq h₀ (P.w_nonneg ..)
  rw [hg'.area] at ha
  rw [show (Strip.rect b D (τ i) |>.tilt (P.w (0,emb v 1) x)).area =
      D.len*τ i - P.w (0,emb v 1) x * D.width from by linarith only [ha]]
  unfold m c
  ring
end
end Erdos137.Price
#print axioms Erdos137.Price.scalar_strip
