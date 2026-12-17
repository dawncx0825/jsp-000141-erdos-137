import GeomStaggered
import GeomStripLate

/- A signal may be supplied by an ideal slot, augmented by a
   constant and finitely many error terms. All these operations
   take place in one common reading context. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} {R : S.Run T L}
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]

structure Fund (R : S.Run T L) (V : Read L.series R.env)
    (c : Cut) (G : ℝ → ℝ) (x : signal L R.Data) : Prop where
  typed : ∀ᶠ b in L.U, (R.env b).Typed c.I (x b)
  read : (L.view c .id 0 G).read x ≤ V

namespace Fund
variable {V : Read L.series R.env} {c : Cut} {G : ℝ → ℝ} {x y : signal L R.Data}

theorem congr (hx : Fund R V c G x) (h : ∀ᶠ b in L.U, x b = y b) :
    Fund R V c G y := by
  refine ⟨hx.typed.congr (h.mono fun b hb => by rw [hb]),?_⟩
  refine Read.le_iff.mpr fun W w hw => ?_
  have hy : ∀ᶠ b in L.U, (R.env b).Typed c.I (y b) := by
    filter_upwards [hx.typed,h] with b ht he
    rwa [← he]
  have ht := (World.sees_read hx.typed).mp (hw.mono hx.read)
  exact (World.sees_read hy).mpr ⟨ht.1,ht.2.congr (h.mono fun b hb => by rw [hb])⟩

theorem add (hx : Fund R V c G x) (hy : Fund R V c G y) : Fund R V c G (x+y) := by
  have h : ∀ᶠ b in L.U, (R.env b).Typed c.I ((x+y) b) := by
    filter_upwards [hx.typed,hy.typed] with b ht he
    exact fun _ _ hw => congrArg₂ (· + ·) (ht hw) (he hw)
  refine ⟨h,Read.le_iff.mpr fun W w hw => ?_⟩
  have ht := (World.sees_read hx.typed).mp (hw.mono hx.read)
  have hs := (World.sees_read hy.typed).mp (hw.mono hy.read)
  exact (World.sees_read h).mpr ⟨ht.1,ht.2.add hs.2⟩

theorem constant (a : ∀ b, L.R b) : Fund R V c G (fun b _ => a b) := by
  have h : ∀ᶠ b in L.U, (R.env b).Typed c.I (fun _ => a b) :=
    .of_forall fun _ _ _ _ => rfl
  exact ⟨h,Read.le_iff.mpr fun W w hw => (World.sees_read h).mpr
    ⟨hw.assigns,W.has_const _ a⟩⟩

theorem sum {I : Type} [Fintype I] {x : I → signal L R.Data}
    (h : ∀ i, Fund R V c G (x i)) : Fund R V c G (∑ i, x i) := by
  induction (univ : Finset I) using Finset.induction_on with
  | empty => rw [sum_empty]; exact constant (fun _ => 0)
  | insert i d hi ih => rw [sum_insert hi]; exact (h i).add ih

theorem layer_le {I : Type} [Fintype I] {F : I → ℝ → ℝ} {x : I → signal L R.Data}
    (h : ∀ i, Fund R V c (F i) (x i)) : layer R.env c 0 F x ≤ V :=
  Finset.sup_le fun i _ => (h i).read

variable [Profiles]

theorem covered (hv : cap R ≤ V) (hg : Radial 0 G) {s : Source P} (hs : supplied R c G s) :
    Fund R V c G (raw R s) :=
  ⟨raw_typed R hs,Read.le_iff.mpr fun _ _ hw =>
    (World.sees_read (raw_typed R hs)).mpr ⟨hw.assigns,raw_has R (hw.mono hv) hg hs⟩⟩

set_option maxHeartbeats 750000 in
theorem correction (hv : cap R ≤ V) (hg : Radial 0 G) (e : Correction R c G) :
    Fund R V c G e.term :=
  by
    refine ⟨e.typed,Read.le_iff.mpr fun W z hz => ?_⟩
    refine (World.sees_read e.typed).mpr ⟨hz.assigns,?_⟩
    have hs := error_available R (hz.mono hv) hg e.s e.u e.f e.val e.nonneg e.page e.tap
      (hz.assigns.typed e.localMap) e.free
    exact hs

end Fund
end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.Fund.correction
#print axioms Erdos137.Relative.Multiplex.Bracket.Fund.add
#print axioms Erdos137.Relative.Multiplex.Bracket.Fund.congr
