import ScalarFrameShadowTree
import ScalarFrameShadowSplit
import ScalarFrameShadowError

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal Cone Finset Erdos137.Up Erdos137.Scalar.Sink
open scoped Classical BigOperators
noncomputable section
variable {P : Type} {D d s : ℕ} {w : P → ℝ} {T U : Finset P}

variable {η c : ℝ} {J : Sector} {f : P → Sector}

inductive Canvas (w : P → ℝ) (η : ℝ) (f : P → Sector) : ℕ → Finset P → Sector → Type
  | leaf {d : ℕ} (l : P) (h : w l = 1/(2:ℝ)^d) : Canvas w η f d {l} (f l)
  | gate {d : ℕ} {T U : Finset P} (a : Angle) (he : a.η = η) (ht : Disjoint T U)
      (left : Canvas w η f (d+1) T a.left) (right : Canvas w η f (d+1) U a.right) :
      Canvas w η f d (T ∪ U) a.mid

theorem Tree.draw (h : Narrow η D) (t : Tree w D d T)
    (hc : |c| ≤ d*η/8) (hi : Located η c J) :
    ∃ f : P → Sector, (∀ l ∈ T, (f l).mass = η^2/100) ∧
    ∀ g, (∀ l ∈ T, g l = f l) → Nonempty (Canvas w η g d T J) := by
  induction t generalizing J c with
  | leaf l hw hd =>
    refine ⟨fun _ => J,fun _ _ => hi.2.2,?_⟩
    intro g hg
    have he : g l = J := hg l (by simp)
    rw [← he]
    exact ⟨.leaf l hw⟩
  | @gate d T U hd ht _ _ ih ik =>
    obtain ⟨a,ha,hj,hl,hr,cl,cr⟩ := h.split hd hc hi
    obtain ⟨f,hf,y⟩ := ih cl hl
    obtain ⟨g,hg,z⟩ := ik cr hr
    refine ⟨fun l => if l ∈ T then f l else g l,?_,?_⟩
    · intro l hm
      by_cases hl : l ∈ T
      · simpa [hl] using hf l hl
      simpa [hl] using hg l ((mem_union.mp hm).resolve_left hl)
    intro k hk
    obtain ⟨L⟩ := y k (fun l hl => (hk l (mem_union_left _ hl)).trans (ite_eq_left hl))
    obtain ⟨R⟩ := z k (fun l hr => (hk l (mem_union_right _ hr)).trans
      (ite_eq_right (fun hl => Finset.disjoint_left.mp ht hl hr)))
    rw [← hj]
    exact ⟨.gate a ha ht L R⟩

open NumberField
variable {K : Type} [Field K] {n : ℕ}

def Canvas.build (M : P → Fin n → Vec K n) (B : Bil K n) (C : Canvas w η f d T J) :
    Circuit K P n η w (fun l _ => f l) d T J := by
  induction C with
  | leaf l hw => exact .leaf l hw (fun _ => rfl) (M l)
  | gate a he hd _ _ ih ik => exact .gate a he.le hd ih ik B

theorem dyadicCanvas (P : Type) [Fintype P] {Z : ℕ} (hz : Z+1=2^d)
    (h : Narrow η (maxDepth P Z d)) :
    ∃ (J : Sector) (f : Leaves P Z → Sector),
      J.mass = η^2/100 ∧ (∀ l, (f l).mass = η^2/100) ∧
      Nonempty (Canvas portion η f 0 univ J) := by
  obtain ⟨J,hj⟩ := h.locate (c:=0) (by rw [abs_zero];have := h.pos;positivity)
  obtain ⟨g,hg,hc⟩ := (dyadicTree P hz).draw h (by simp) hj
  exact ⟨J,g,hj.2.2,fun i => hg i (mem_univ _),hc g (fun _ _ => rfl)⟩

end
end Erdos137.Scalar.Frame.Cold.Shadow
