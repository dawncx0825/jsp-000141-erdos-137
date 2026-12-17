import GeomInput

/- The true slot errors are incurred once per occupied slot.
   Neither the prelude nor the terminal spends a slot error. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade Prelude
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ} (R : S.Run T L)
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {I : Type} [Fintype I] {u B r₀ : ℝ} {c : Sector}

def position (P : Mux K A J D N) (i : D) : ℕ → Source P
  | 0 => .empty
  | j+1 => if h : j < N then .slot i ⟨j,h⟩ (P.core i)
    else .terminal ⟨i,Fin.last N,P.core i⟩

structure Group (S : Mux.Schedule P v κ) (T u B r₀ : ℝ) (c : Sector) (I : Type) where
  f : I → D
  b : ∀ i, Bounds P (f i) (S.γ (f i)) u B r₀
  late : ∀ i, Late P (f i) u B T
  start : ∀ i, T^2+B ≤ 2*Prelude.step P T (f i) 0
  base : ∀ i, 2*r₀ ≤ (P.base (f i)).lo
  norm : S.h = 1
  slope : ∀ i, 0 ≤ S.δ (f i) + (P.win (f i)).slope v κ
  sector : ∀ i, (P.win (f i)).cut = Cut.full c

namespace Group
variable (G : Group S T u B r₀ c I)

def col (i : I) := ((G.b i).fit (G.late i)).strip.column
def localSignal (i : I) (j : ℕ) := raw R (position P (G.f i) j)
def charge := ∑ t : I × Fin N, S.slotErr T false (G.f t.1) t.2

structure Reads (V : Read L.series R.env) : Prop where
  paid : cap R ≤ V
  input : ∀ i, ∀ j ≤ N+1, Fund R V (.full c) ((G.col i).G j) (G.localSignal R i j)

omit [Finite X] [Nonempty X] [Fintype I] in
theorem actual_typed (i : I) (j : Fin N) : ∀ᶠ k in L.U,
    (R.env k).Typed (P.win (G.f i)).cut.I (raw R (.slot (G.f i) j (P.core (G.f i))) k) := by
  filter_upwards [R.sig_typed (G.f i)] with k hk
  intro x y he
  simp only [raw]
  rw [hk (he.1 (P.page (G.f i) j)),he.2 ⟨G.f i,j.castSucc,P.core (G.f i)⟩
    (P.win (G.f i)).cut.le]

set_option maxHeartbeats 1000000 in
theorem reads [L.WindowLaws] [Profiles] :
    ∃ V : Read L.series R.env, V.UB (cap R) (const L.U G.charge) ∧ G.Reads R V := by
  let query (t : I × Fin N) : Read L.series R.env :=
    (L.view (P.win (G.f t.1)).cut .id 0 ((G.col t.1).G (t.2.val+1))).read
      (raw R (.slot (G.f t.1) t.2 (P.core (G.f t.1))))
  obtain ⟨V,hV,hc,h⟩ := cover_readings R query
    (fun t => S.slotErr T false (G.f t.1) t.2)
    (fun t => (G.b t.1).slot R G.norm (G.late t.1) t.2 (G.slope t.1))
  refine ⟨V,hV,hc,fun i j hj => ?_⟩
  rw [← G.sector i]
  cases j with
  | zero => exact Fund.constant (fun _ => 0)
  | succ j =>
    rw [localSignal,position]
    split
    · rename_i hlt
      exact ⟨G.actual_typed R i ⟨j,hlt⟩,h (i,⟨j,hlt⟩)⟩
    · have he : j = N := by omega
      subst j
      exact Fund.covered hc ((G.col i).available _ (by omega))
        ((G.b i).terminal R G.norm (G.late i))

end Group
end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.Group.reads
