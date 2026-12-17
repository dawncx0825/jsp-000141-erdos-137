import PriceRebate
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open Scalar Erdos137.Scalar.Frame Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {J γ : Type} {F : Type} [Field F] [NumberField F]
  (o : Option J → ℕ) (top : Option J → ℝ) (R c : ℝ) (n : ℕ) (f : Flag F)

structure Pace : Prop where
  nn : 0 ≤ c
  lo : ∀ i, 3*c ≤ top i
  hi : ∀ i, top i + 3*c ≤ R
  spaced : ∀ i j, o i < o j → top j + 3*c ≤ top i

def floorDepth (γ : Type) : γ ⊕ Fin (n+1) ⊕ J → ℝ :=
  Sum.elim (fun _ => R) (Sum.elim (fun _ => top none - (n:ℝ)/2*f.w) (fun i => top (some i)))

def panelDepth (γ : Type) : γ ⊕ Fin (n+1) ⊕ J → ℝ :=
  Sum.elim (fun _ => R) (Sum.elim (weightedTop f n (top none)) (fun i => top (some i)))

theorem pace_bound {X Y : Type} [Fintype X] [Fintype Y] (lag : X → ℝ)
    (u v : Y → ℝ) (a d b : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ a ≤ c ∧ d ≤ c ∧ b ≤ c ∧
      (∀ i, lag i ≤ c) ∧ (∀ j, u j ≤ c) ∧ (∀ j, v j ≤ c) := by
  have hh {S : Type} [Fintype S] (f : S → ℝ) : ∃ c : ℝ, ∀ i, f i ≤ c := by
    obtain ⟨c,hc⟩ := (Set.finite_range f).bddAbove
    exact ⟨c,fun i => hc (Set.mem_range_self _)⟩
  obtain ⟨l,hl⟩ := hh lag
  obtain ⟨i,hi⟩ := hh u
  obtain ⟨j,hj⟩ := hh v
  refine ⟨max (max (max a d) (max b 0)) (max l (max i j)),by grind,by grind,by grind,
    by grind,fun k => (hl k).trans (by grind),fun k => (hi k).trans (by grind),
    fun k => (hj k).trans (by grind)⟩

variable {o top R c n f}

theorem Pace.mono (h : Pace o top R c) {a : ℝ} (ha : 0 ≤ a) (hle : a ≤ c) :
    Pace o top R a :=
  ⟨ha,fun i => by linarith only [h.lo i,hle],fun i => by linarith only [h.hi i,hle],
    fun i j hij => by linarith only [h.spaced i j hij,hle]⟩

theorem Pace.panel (h : Pace o top R c) (hw : (n:ℝ)/2*f.w ≤ c)
    (i : γ ⊕ Fin (n+1) ⊕ J) : 0 ≤ panelDepth top R n f γ i ∧ panelDepth top R n f γ i ≤ R := by
  rcases i with i|i|i
  · exact ⟨by change 0 ≤ R;linarith only [h.lo none,h.hi none,h.nn],le_rfl⟩
  · obtain ⟨hl,hr⟩ := top_le f n (top none) i
    exact ⟨(show 0 ≤ top none - (n:ℝ)/2*f.w by linarith only [h.lo none,hw,h.nn]).trans hl,
      hr.trans (by linarith only [h.hi none,hw,h.nn])⟩
  exact ⟨by change 0 ≤ top (some i);linarith only [h.lo (some i),h.nn],
    by change top (some i) ≤ R;linarith only [h.hi (some i),h.nn]⟩

theorem Pace.earlier (h : Pace o top R c) (hw : (n:ℝ)/2*f.w ≤ c)
    (i j : Fin (n+1) ⊕ J) (hij : o (part i) < o (part j)) :
    top (part j) + 2*c ≤ floorDepth top R n f γ (.inr i) := by
  have he := h.spaced _ _ hij
  cases i with
  | inl i =>
    change top (part j) + 3*c ≤ top none at he
    change _ ≤ top none - (n:ℝ)/2*f.w
    linarith only [he,hw]
  | inr i =>
    change top (part j) + 3*c ≤ top (some i) at he
    change _ ≤ top (some i)
    linarith only [he,h.nn]
end
end Erdos137.Price
#print axioms Erdos137.Price.Pace.earlier
