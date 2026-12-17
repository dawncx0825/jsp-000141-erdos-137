import PriceLater
import PriceSpan

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j : ℕ} {g : Strip b} {D : Band}
  {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

variable {β : Type} [Finite β] {U d v : ℝ}
  (A : BProbe L I (fun _ => β → b.alphabet K))

theorem residual_row (R Z W : Form (b.alphabet K) β) (y : 𝓞 K)
    (hd : 0 ≤ d) (hv : d ≤ v) (hu : v ≤ U)
    (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (hb : D.hi * U ≤ b.energy)
    (hy : (y:K) ≠ 0) (hh : j * P.w s (P.of y) ≤ D.lo * (v-d))
    (hz : (tap d : BProbe L I (fun _ => b.alphabet K)).pull
      (fun _ => Z.toAddMonoidHom) ≤ A)
    (hw : (tap v : BProbe L I (fun _ => b.alphabet K)).pull
      (fun _ => W.toAddMonoidHom) ≤ A)
    (heq : ∀ t, R t = modO _ y * Z t + W t) :
    ((T.jet I s j (Strip.rect b D U)).pull (literalRow T R.toAddMonoidHom)).defect A ≤
      (j:ℝ) * (D.len * (U-d)) - D.width * (j * (Scalar.price (s.2 (y:K)) / (p.val:ℝ)^s.1)) := by
  by_cases hm : j = 0
  · simp [hm,T.jet_zero I hs,defect]
  have h₀ := hd.trans hv
  have hg := Strip.rect_flat (h₀.trans hu) hb
  have hv' := Strip.rect_flat h₀
    ((mul_le_mul_of_nonneg_left hu D.hi_pos.le).trans hb)
  have hf := Strip.rect_flat hd
    ((mul_le_mul_of_nonneg_left (hv.trans hu) D.hi_pos.le).trans hb)
  have ht := flat_tilt hf hv' (mul_nonneg (Nat.cast_nonneg _) (P.w_nonneg ..)) hh
  have high : (Strip.rect b D v).High D (j * P.w s (P.of y)) := by
    refine ⟨hv'.onBand,fun r hr => ?_⟩
    rw [hv'.of_mem hr]
    exact hh.trans (mul_le_mul hr.1 (sub_le_self _ hd) (sub_nonneg.mpr hv) (D.mem_pos hr).le)
  have hle : Strip.rect b D v ≤ Strip.rect b D U :=
    (Strip.le_rect (h₀.trans hu)).mpr ⟨hv'.onBand,fun r hr => (hv'.ceil r hr).trans hu⟩
  have hz' := (covered_literal T I Z.toAddMonoidHom s j hf.ceil hd).trans hz
  have hw' := (covered_literal T I W.toAddMonoidHom s j hv'.ceil h₀).trans hw
  refine (delayed_literal T I R.toAddMonoidHom Z.toAddMonoidHom W.toAddMonoidHom 0 A hs hj
    (Nat.pos_of_ne_zero hm) (x:=1) (by simp) hy hg.onBand high hle ht hz' hw' ?_ ?_).trans_eq ?_
  · have h : literalRow T (β:=β) 0 = 0 := by funext i; ext t; simp [literalRow]
    rw [h,pull_zero];exact bot_le
  · intro t
    simp [heq]
  · simp only [hg.area,hf.area,mul_sub D.len]
    simp

end
end Erdos137.Price
#print axioms Erdos137.Price.residual_row
