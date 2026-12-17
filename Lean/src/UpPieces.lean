import UpBands
import PriceTrace

namespace Erdos137.Up.Mesh
open Finset NumberField Erdos137.Shift Erdos137.Price Erdos137.Relative.Joint
open scoped Classical
noncomputable section
variable {t : ℝ} (m : Mesh t)
theorem covered {u : ℝ} (hu : 1 ≤ u) (ht : u < t) : ∃ x : ↥m.s, u ∈ m.band x := by
  by_contra! he
  have hs := m.telescope (fun x => if x ≤ u then (1:ℝ) else 0) 1 m.start
  rw [ite_eq_left hu,ite_eq_right ht.not_ge,sub_zero] at hs
  have hh : (1:ℝ) = 0 := hs.trans (sum_eq_zero (fun x hx => by
    have hx' : x ≤ u ↔ m.right x ≤ u :=
      ⟨fun h => le_of_not_gt (fun hy => he ⟨x,hx⟩ ⟨h,hy⟩),fun h => (m.lt x hx).le.trans h⟩
    simp only [hx',sub_self,ite_self]))
  exact one_ne_zero hh

theorem unique {u : ℝ} {x y : ↥m.s} (hx : u ∈ m.band x) (hy : u ∈ m.band y) : x = y := by
  by_contra h
  rcases m.separation h with e|e
  · exact hx.2.not_ge (e.trans hy.1)
  exact hy.2.not_ge (e.trans hx.1)

variable {E : Type} [Field E] [NumberField E] (W : Actual E)
abbrev Marked := Σ σ : Gal(E/ℚ), ↥(m.active W σ)

def listMap : Fin (Fintype.card (m.Marked W)) ≃ m.Marked W :=
  (Fintype.equivFin _).symm

theorem list_sum (f : Gal(E/ℚ) → ↥m.s → ℝ) :
    (∑ i, f (m.listMap W i).1 (m.listMap W i).2.val) =
      ∑ σ, ∑ x ∈ m.active W σ, f σ x := by
  rw [Equiv.sum_comp (m.listMap W) (fun a => f a.1 a.2.val),Fintype.sum_sigma]
  refine sum_congr rfl fun σ _ => ?_
  exact (Finset.sum_subtype _ (fun _ => Iff.rfl) (f σ)).symm

variable (hn : Nonempty (m.Marked W)) {b : ℝ} (hb : 0 < b)

def pieces (hn : Nonempty (m.Marked W)) (hb : 0 < b) : Pieces E where
  N := Fintype.card (m.Marked W)
  pos := Fintype.card_pos_iff.mpr hn
  band i := (m.band (m.listMap W i).2.val).scale b hb
  label i := (m.listMap W i).1
  apart := by
    intro i j hij h
    have he : (m.listMap W i).2.val ≠ (m.listMap W j).2.val := by
      intro h'
      apply hij.ne
      apply (m.listMap W).injective
      generalize m.listMap W i = x, m.listMap W j = y at h h' ⊢
      obtain ⟨σ,⟨u,hu⟩⟩ := x
      obtain ⟨τ,⟨v,hv⟩⟩ := y
      change σ = τ at h
      change u = v at h'
      subst τ
      subst v
      rfl
    exact (m.separation he).imp (mul_le_mul_of_nonneg_left · hb.le) (mul_le_mul_of_nonneg_left · hb.le)

theorem pieces_fit : Fits (m.pieces W hn hb) b 1 t := by
  intro i
  let x := (m.listMap W i).2.val
  simp only [pieces,OAI.NumberTheory.Beal.Band.lo_scale,OAI.NumberTheory.Beal.Band.hi_scale,
    mul_div_cancel_left₀ _ hb.ne']
  exact ⟨m.ge _ x.property,m.top _ x.property⟩

variable (hk : ∀ σ, knots 1 t (W σ) ⊆ m.s)
  (hbit : ∀ σ u, 0 < u → (W σ).eval u = 0 ∨ (W σ).eval u = 1)

include hk hbit in
theorem pieces_eval [IsGalois ℚ E] (g : Gal(E/ℚ)) (u : ℝ) (hu : 1 ≤ u) (ht : u < t) :
    (bundle (m.pieces W hn hb) hb (fun _ => 1) g).eval u = (W g).eval u := by
  obtain ⟨x,hx⟩ := m.covered hu ht
  rw [bundle_eval]
  simp only [pieces,OAI.NumberTheory.Beal.Band.lo_scale,OAI.NumberTheory.Beal.Band.hi_scale,
    mul_div_cancel_left₀ _ hb.ne',atLabel]
  let f := fun σ (y : ↥m.s) => if (m.band y).lo ≤ u ∧ u < (m.band y).hi then (if σ = g then (1:ℝ) else 0) else 0
  change (∑ i, f (m.listMap W i).1 (m.listMap W i).2.val) = _
  rw [m.list_sum W f,sum_eq_single g]
  · rw [m.is_marked W hbit g,sum_eq_single x]
    · rw [m.stable _ (hk g) x.property hx.1 hx.2]
      simp [f,hx.1,hx.2]
    · exact fun y _ hy => by rw [show f g y = 0 from ite_eq_right (fun h => hy (m.unique (x:=y) h hx)),mul_zero]
    simp
  · exact fun σ _ hσ => by simp [f,hσ]
  simp

end
end Erdos137.Up.Mesh
#print axioms Erdos137.Up.Mesh.pieces_eval
