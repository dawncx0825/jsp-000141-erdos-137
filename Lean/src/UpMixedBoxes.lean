import UpLattice
import UpPoleBudget

namespace Erdos137.Up
open NumberField Real Filter Finset OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Erdos364.Relative
open NeutralSubstitution (Row Box logBand)
open scoped Classical
noncomputable section
variable {K F G : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra F K]
  [Fintype G] (φ : Gal(K/ℚ)) (D : Band) (S T : Finset (FinPlace K))
  (fl : FinPlace K → Erdos364.Relative.Flag F) (y : FinPlace K → K) (n : FinPlace K → ℕ)
  (p : G → K) (L : Band → Row K → Prop)

def directions : (↥S ⊕ G) → Row K :=
  Sum.elim (fun v => (Neutral.flagBox φ (fl v) default).b 0) (fun g => ![1,p g])

def flagMass := weighted S (fun v => (fl v).w)

theorem flagMass_nn : 0 ≤ flagMass S fl :=
  sum_nonneg fun v _ => mul_nonneg v.place.weight_pos.le (fl v).w_nonneg

local notation "B" => localBoxes φ D S T fl y n
local notation "W" => flagMass S fl

theorem mixed_boxes {Δ ε : ℝ} (he : 0 < ε)
    (hd : Disjoint S T) (hy : ∀ v ∈ T, v.abv (y v) ≤ 1)
    (hp : ∀ v ∈ T, ∃ g, y v = p g)
    (hn : (D.hi-D.lo)*W ≤ ε*D.lo)
    (hl : (2*Δ-ε/2)*D.lo ≤ weighted T (poleLog n))
    (hu : weighted T (poleLog n) ≤ (2*Δ+ε/2)*D.lo)
    (hf : ∀ x : Row K, x ≠ 0 → weighted S (flagLine φ D fl x) ≤ W/2-2*ε)
    (hc : ∀ x : Row K, x ≠ 0 → weighted T (poleLine y n x) ≤ (Δ+ε/2)*D.lo)
    (hm : ∀ x, x ≠ 0 → (∀ v, (B v).Contains v x) →
      (∀ v : InfinitePlace K, ∀ i, v (x i) ≤ exp (-((Δ-ε)*D.lo))) → L D x) :
    Boxes (directions φ S fl p) B (S ∪ T) (↑S) L D D.lo (Δ-ε) (ε/2) (Δ+W/2+2*ε) := by
  obtain ⟨h₁,h₂,h₃⟩ := pole_budget D.pos D.lt.le (flagMass_nn S fl) he hn hl hu
  refine ⟨?_,local_unit φ D S T fl y n hy,?_,local_exact φ D S T fl y n,?_,?_,?_,hm⟩
  · intro v hv
    have h := not_or.mp (mt mem_union.mpr hv)
    simp only [localBoxes,ite_eq_right h.1,ite_eq_right h.2]
  · intro v hv
    by_cases h : v ∈ S
    · refine ⟨.inl ⟨v,h⟩,?_⟩
      rw [localBoxes,ite_eq_left h]
      rfl
    · have ht := (mem_union.mp hv).resolve_left h
      obtain ⟨g,hg⟩ := hp v ht
      refine ⟨.inr g,?_⟩
      rw [localBoxes,ite_eq_right h,ite_eq_left ht,hg]
      rfl
  · rw [box_vol φ D S T fl y n hd]
    exact h₁
  · rw [box_top φ D S T fl y n hd]
    rw [← add_assoc]
    exact h₂
  · intro x hx
    rw [← charged,box_line φ D S T fl y n hd]
    exact h₃ _ _ (hf x hx) (hc x hx)

end
end Erdos137.Up
#print axioms Erdos137.Up.mixed_boxes
