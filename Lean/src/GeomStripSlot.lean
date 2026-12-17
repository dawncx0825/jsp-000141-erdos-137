import GeomStrip
import GeomOrdinary

/- From the concrete moving profiles to the original physical
   windows. There is no charge on the artificial first position.
   The terminal uses its own noise tap. -/
noncomputable section
namespace Erdos137.Relative
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade
open scoped Classical

namespace Cascade.Strip
variable {n : ℕ} {u B : ℝ} (s : Strip n u B)

theorem covered {i : ℕ} (hi : i+1 < n) {I : Band}
    (hl : I.lo ≤ s.l i) (hu : s.l (i+1) ≤ I.hi) :
    s.band i ⊆ (I : Set ℝ) := by
  intro r h
  have hr := I.pos.trans_le (hl.trans h.1.le)
  exact ⟨hl.trans h.1.le,
    (le_mul_of_one_le_right hr.le (le_add_of_nonneg_right s.margin)).trans_lt
      ((h.2 hi).trans_le hu)⟩

theorem window {i : ℕ} (hi : i < n) {I : Band}
    (hb : s.band i ⊆ (I : Set ℝ)) {a t c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hh : s.h i ≤ a + t) (hf : s.f (i+1) + s.φ (i+1)/s.r₀ ≤ a)
    {r : ℝ} (hr : 0 < r) : s.G i r ≤ a + I.lid 0 t c r := by
  by_cases he : r ∈ s.band i
  · rw [I.lid_of_mem _ _ _ (hb he)]
    exact (s.tap_bound i hi hr).trans (hh.trans
      (add_le_add le_rfl (le_max_of_le_right (le_add_of_nonneg_right (div_nonneg hc hr.le)))))
  have hg : 0 ≤ I.lid 0 t c r := (I.window_lid 0 t c).le hr
  refine le_trans ?_ (le_add_of_nonneg_right hg)
  rw [G,rise_of_notMem _ _ he]
  apply max_le _ ha
  unfold P raised
  split
  · exact (add_le_add le_rfl (div_le_div_of_nonneg_left (s.nonneg _ hi) s.pos ‹_›)).trans hf
  exact ha

theorem no_prelude (s : Strip (n+2) u B) (he : s.l 0 = s.l 1) :
    s.band 0 = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro r h
  have hr := (s.pos.trans_le (s.lo 0 (by omega))).trans h.1
  have hw := (le_mul_of_one_le_right hr.le (le_add_of_nonneg_right s.margin)).trans_lt
    (h.2 (by omega))
  exact (h.1.trans (hw.trans_eq he.symm)).false

end Cascade.Strip

namespace Multiplex.Bracket
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} (R : S.Run T L)
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]

theorem strip_slot [L.WindowLaws] [Profiles] (i : D) (j : Fin N)
    {u B : ℝ} (s : Strip (N+2) u B)
    (hl : (P.band i j).lo ≤ s.l (j.val+1))
    (hu : s.l (j.val+1+1) ≤ (P.band i j).hi)
    (hc : 0 ≤ S.δ i + (P.win i).slope v κ)
    (hh : s.h (j.val+1) = P.level S.h T ⟨i,j.castSucc,P.core i⟩)
    (hf : s.f (j.val+1+1) + s.φ (j.val+1+1)/s.r₀ ≤ (S.port T i).level j) :
    ((L.view (P.win i).cut .id 0 (s.G (j.val+1))).read
      (raw R (.slot i j (P.core i)))).UB (cap R) (const L.U (S.slotErr T false i j)) := by
  have hi : j.val+1 < N+2 := by omega
  apply ideal_slot R i j (P.core i) (s.available _ hi)
  · intro r hr
    have he : s.h (j.val+1) = (S.port T i).level j + P.top i j := by
      rw [hh]
      simp [Mux.level,Mux.core,Mux.Schedule.port]
    exact s.window hi (s.covered (by omega) hl hu) ((R.ok.port i).level j) hc he.le hf hr
  · intro r hr
    exact (s.tap_bound _ hi hr).trans_eq hh

end Multiplex.Bracket
end Erdos137.Relative
#print axioms Erdos137.Relative.Cascade.Strip.no_prelude
#print axioms Erdos137.Relative.Multiplex.Bracket.strip_slot
