import GeomGather
import GeomGridPhase

/- Fix the reserve before taking the inner limit in u. All marker
   signals then have their live profile at the same T. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Profile Filter Finset Cascade Prelude
open scoped Classical Topology BigOperators

namespace Bracket.Blueprint

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {S : Mux.Schedule P v κ}
  {I : Type} [Fintype I] {c : Sector}
  (G : Blueprint S c I) {ε : ℝ}

theorem inner (hε : 0 < ε) (loss : ℝ) :
    ∃ r₀ B : ℝ, 0 < r₀ ∧ 0 < B ∧ loss ≤ B/2*r₀ ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ T in atTop, G.Ready ε u B r₀ T := by
  obtain ⟨r,B,u,hp,hB,hu,_,hL,h⟩ := G.prepare hε loss
  obtain ⟨_,ha⟩ := h.exists
  refine ⟨r,B,hp,hB,hL,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with w hw he
  change (0:ℝ) < w at hw
  change w < u at he
  filter_upwards [eventually_all.mpr (fun i => late P (G.f i) hw B),h] with T hl ht
  refine ⟨hw,he.le.trans ha.small,ha.reserve,hl,ht.start,le_trans ?_ ht.error⟩
  gcongr

variable {u B r₀ T : ℝ} {L : ScaledModel v κ}
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  (h : G.Ready ε u B r₀ T) (R : S.Run T L) (y : Signal R)

structure Witness (m : ℕ) (start : I → ℕ) where
  x : I → ℕ → signal L R.Data
  step : ∀ V, (G.build h).Reads R V → ∀ q < m,
    Async.Step start V (.full c) (G.build h).col x q
  endpt : ∀ i, ∀ᶠ b in L.U, (G.build h).localSignal R i (N+1) b = x i (N+1) b
  w : I → ∀ j, R.Data j → L.B
  g : I → L.I → L.B
  size : ∀ i, ∀ᶠ k in L.u, (L.lab k).av (g i k) =
      Real.exp (-((((G.build h).col i).d 0 + ((G.build h).col i).δ 0) / L.b k))
  lifted : ∀ i, ∀ᶠ j in L.U, (R.env j).Typed c (w i j) ∧
      ∀ r, w i j r ∈ (L.lab j.1).S j.2 ∧ L.red j (w i j r) = x i 0 j r
  signal_eq : ∀ i, ∀ᶠ j in L.U, (fun r => g i j.1 * w i j r) = y (G.f i) j.1

theorem packet [L.WindowLaws] [Bose] [Profiles] (hb : 0 ≤ B)
    {m : ℕ} {start : I → ℕ} (last : ∀ i, start i + (N+1) ≤ m)
    (W : G.Witness h R y m start) : Packet R y G.f ε :=
  ((G.build h).packet R h.positive.le h.small hb y start W.x last W.step W.endpt
    W.w W.g W.size W.lifted W.signal_eq).mono (G.budget h)

end Bracket.Blueprint

namespace Gather
open NumberField
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) (U : Joint.Common E) {κ M : ℝ} (hM : 0 ≤ M) {n : ℕ}

def sector (m : Mark G) := (G.group m.1).I m.2

theorem same_cut (m : Mark G) (p : Clock.Selected (pin G D m) n) :
    (((G.mux P).grid g n).win p.val).cut = Cut.full (sector G m) := by
  change ((G.mux P).win p.val.1).cut = _
  obtain ⟨j,hj⟩ := p.property
  rw [← hj]
  rfl

def setup (hM : 0 ≤ M) (m : Mark G) (ρ : Routing.Radii ((G.mux P).grid g n))
    (κ C : ℝ) :
    Bracket.Blueprint (Routing.schedule U _ κ ρ) (sector G m) (Clock.Selected (pin G D m) n) where
  f p := p.val
  M _ := κ*C
  φ := Clock.bias (pin G D m) (G.mux P) g M
  positive p j := (Clock.bias_bound (pin G D m) (G.mux P) g M hM p j).1
  norm := rfl
  slope p := by
    obtain ⟨j,hj⟩ := p.property
    simp only [Routing.schedule,Win.slope_zero,add_zero,Mux.discount]
    change 0 ≤ -κ * ((G.mux P).win p.val.1).tau
    rw [← hj]
    change 0 ≤ -κ * 0
    simp
  sector := same_cut G P g m

end Gather
end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.Bracket.Blueprint.inner
#print axioms Erdos137.Relative.Multiplex.Bracket.Blueprint.packet
#print axioms Erdos137.Relative.Multiplex.Gather.setup
