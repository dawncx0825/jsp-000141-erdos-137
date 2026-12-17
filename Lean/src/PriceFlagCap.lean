import PriceFlagSeed
import PriceDeckTilt
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : Module.finrank ℚ F = 2)
  (v : FinPlace E) (P : Prism v.resPrime E) {χ : ℂ_[v.resPrime]} {w : ℝ}
  (hw : 0 ≤ w) (hχ : ‖χ‖ = Real.exp (-w)) {r n : ℕ}
  (z : Fin 2 → 𝓞 E) (f : Flag F) (d : Branch E r → Fin (n+1) → ℕ) (a : ℝ)

include hw hχ in
set_option maxHeartbeats 1000000 in
theorem flag_cap (h : DeckCharge (realSlot v) (flagSym hF v P z f χ n) 0 d
      (a + (depthSum d:ℝ)*((n:ℝ)/2*w))) :
    ∃ (lag : ℝ) (N : ℕ), 0 ≤ lag ∧ ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u}
      {b : Budget v.resPrime} (T : Jets.Frame L P b) (I : Sector) {D : Band}
      {g : Strip b} (F₀ : Fin (n+1) → Strip b) (x : P.R),
      r ≤ b.shifts → N ≤ b.n → P.isTeich x → x ≠ 0 →
      g.High D (lag + P.w (0,emb v 1) x) →
      (∀ i, (F₀ i).High D (P.w (0,emb v 1) x + i.val*w)) →
      (∀ i, F₀ i ≤ g) →
      (deck T I (realSlot v) d (prismMark v P (flagConj hF) z n) g).defect
        ((stripBundle T I F₀).pull (matrixAct T (P.of.mapMatrix (flagMatrix E f n)))) ≤
        (depthSum d:ℝ)*g.area - D.width*(a + (depthSum d:ℝ)*(P.w (0,emb v 1) x + n/2*w)) := by
  obtain ⟨lag,N,h₀,h⟩ := h
  refine ⟨lag,N,h₀,?_⟩
  intro ι u L b T I D g F₀ x hr hn ht hx hg hf hle
  let s := (0,emb v 1)
  let q (i : Fin (n+1)) := P.teich 0 χ ^ i.val
  have hq (i) : P.isTeich (q i) := P.teich_pow (P.isTeich_teich ..) _
  have ho (i) : P.ev s (q i) ≠ 0 := by
    rw [show q i = _ ^ i.val from rfl,map_pow]
    exact pow_ne_zero _ (P.teich_ne (P.isTeich_teich ..) (teich_weight v P hw hχ s).1 s)
  have hz (i) : q i ≠ 0 := fun e => ho i (by rw [e,map_zero])
  have hh (i) : (F₀ i).High D (P.w s (x*q i)) := by
    rw [P.w_mul (P.teich_ne ht hx s) (ho i),show q i = _ ^ i.val from rfl,
      P.w_pow,(teich_weight v P hw hχ s).2.1]
    exact hf i
  refine (deck_tilt T I (realSlot v) d (prismMark v P (flagConj hF) z n)
    _ (flagMatrix_det f v P n) q x ht hx hq hz s F₀ hh hle hg.1).trans ?_
  have he : (fun l : Branch E r => prismMark v P (flagConj hF) z n l *
      (P.of.mapMatrix (flagMatrix E f n)).adjugate * diagonal q) = flagSym hF v P z f χ n :=
    funext fun l => (flagMark_rho (flagConj hF l) f z v P χ n).symm
  rw [he]
  have hs (l : Branch E r) : (realSlot v l).1 ≤ b.shifts :=
    (Nat.le_of_lt_succ l.1.isLt).trans hr
  have hc := h T I hs hn (hg.tilt (P.w_nonneg ..))
  have hb : deck T I (realSlot v (D:=r)) 0 (flagSym hF v P z f χ n) (g.tilt (P.w s x)) = ⊥ := by
    rw [deck_axis]
    refine eq_bot_iff.mpr (Finset.sup_le fun l _ => Finset.sup_le fun i _ => ?_)
    simp [T.jet_zero I (hs l)]
  have ha := Strip.area_sub_tilt_eq (hg.mono (le_add_of_nonneg_left h₀)) (P.w_nonneg ..)
  dsimp only [s] at hb ⊢
  rw [hb] at hc
  have hd : depthSum (0 : Branch E r → Fin (n+1) → ℕ) = 0 := by simp [depthSum]
  simp only [hd,Nat.cast_zero,zero_mul,cap_bot] at hc
  linear_combination hc - (depthSum d:ℝ)*ha

end
end Erdos137.Price
#print axioms Erdos137.Price.flag_cap
