import GeomLiveRadius

/- Select the common radius cutoff, allowance and width once,
   before passing to the limit in the actual schedule. This
   choice is uniform over all later scales. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Bracket
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice ProbeCalculus Profile Asymptotic Filter Finset Cascade Prelude
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {S : Mux.Schedule P v κ}
  {I : Type} [Fintype I] {c : Sector}

structure Blueprint (S : Mux.Schedule P v κ) (c : Sector) (I : Type) where
  f : I → D
  M : I → ℝ
  φ : I → ℕ → ℝ
  positive : ∀ i j, 0 ≤ φ i j
  norm : S.h = 1
  slope : ∀ i, 0 ≤ S.δ (f i) + (P.win (f i)).slope v κ
  sector : ∀ i, (P.win (f i)).cut = Cut.full c

namespace Blueprint
variable (G : Blueprint S c I) {u B r₀ T ε : ℝ}

theorem cutoff : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ i, 2*r₀ ≤ (P.base (G.f i)).lo := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, 2*r ≤ (P.base (G.f i)).lo := by
    apply eventually_all.mpr
    intro i
    have he := (P.base (G.f i)).pos
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show 0 < (P.base (G.f i)).lo / 2 by linarith))] with r hr
    linarith
  exact (h.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists.imp
    (fun _ he => ⟨he.2,he.1⟩)

private theorem enough {r₀ : ℝ} (hp : 0 < r₀) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∀ᶠ B : ℝ in atTop, x ≤ B/a*r₀ := by
  filter_upwards [eventually_ge_atTop (x/r₀*a)] with B h
  exact (div_le_iff₀ hp).mp ((le_div_iff₀ ha).mpr h)

theorem reserves (hp : 0 < r₀) (hb : ∀ i, 2*r₀ ≤ (P.base (G.f i)).lo) :
    ∀ᶠ B : ℝ in atTop, ∀ i, Reserve P (G.f i) (S.γ (G.f i)) (G.M i) B r₀ (G.φ i) := by
  apply eventually_all.mpr
  intro i
  have h₁ := eventually_all.mpr (fun j =>
    enough hp (show (0:ℝ) < 8 by norm_num) |S.γ (G.f i) j|)
  have h₂ := enough hp (show (0:ℝ) < 8 by norm_num) |G.M i|
  have h₃ : ∀ᶠ B : ℝ in atTop, ∀ j, |P.top (G.f i) j| ≤ B/16 := by
    apply eventually_all.mpr
    intro j
    filter_upwards [eventually_ge_atTop (|P.top (G.f i) j| * 16)] with B h
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mpr h
  have h₄ := eventually_all.mpr (fun j : Fin (N+2) =>
    enough hp (show (0:ℝ) < 16 by norm_num) (G.φ i j.val))
  filter_upwards [h₁,h₂,h₃,h₄,eventually_gt_atTop (0:ℝ)] with B ha hm ht hc hB
  exact ⟨hp,hB,hb i,ha,hm,ht,fun j hj => ⟨G.positive i j,hc ⟨j,hj⟩⟩⟩

structure Ready (G : Blueprint S c I) (ε u B r₀ T : ℝ) : Prop where
  positive : 0 < u
  small : u ≤ 1
  reserve : ∀ i, Reserve P (G.f i) (S.γ (G.f i)) (G.M i) B r₀ (G.φ i)
  later : ∀ i, Late P (G.f i) u B T
  start : ∀ i, T^2+B ≤ 2*Prelude.step P T (G.f i) 0
  error : (Fintype.card I : ℝ) * (4*((N+2:ℕ):ℝ)*B*u) +
      (∑ t : I × Fin N, S.slotErr T false (G.f t.1) t.2) ≤ ε

def build (h : G.Ready ε u B r₀ T) : Group S T u B r₀ c I where
  f := G.f
  b i := (h.reserve i).bounds h.positive h.small (h.later i)
  late := h.later
  start := h.start
  base i := (h.reserve i).base
  norm := G.norm
  slope := G.slope
  sector := G.sector

theorem budget (h : G.Ready ε u B r₀ T) :
    (G.build h).error + (G.build h).charge ≤ ε := by
  rw [Group.error_eq _ (fun i => balanced _)]
  exact h.error

theorem edge (h : G.Ready ε u B r₀ T) (i : I) (j : Fin (N+2)) :
    Cascade.D ((G.build h).col i) j.val =
      (route P).weight T (G.f i) j + radii (G.M i) (S.γ (G.f i)) j :=
  (h.reserve i).exact h.positive h.small (h.later i) j

theorem prepare (hε : 0 < ε) (loss : ℝ) :
    ∃ r₀ B u : ℝ, 0 < r₀ ∧ 0 < B ∧ 0 < u ∧ u ≤ 1 ∧ loss ≤ B/2*r₀ ∧
      ∀ᶠ T in atTop, G.Ready ε u B r₀ T := by
  obtain ⟨r,hp,hb⟩ := G.cutoff
  obtain ⟨B,hr,hB,hL⟩ := ((G.reserves hp hb).and
    ((eventually_gt_atTop (0:ℝ)).and (enough hp (show (0:ℝ)<2 by norm_num) loss))).exists
  let C := (Fintype.card I:ℝ) * (4*((N+2:ℕ):ℝ)*B)
  have hc : 0 ≤ C := by unfold C; positivity
  let u := min 1 (ε/2/(C+1))
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := min_le_left _ _
  have ha : C*u ≤ ε/2 := by
    have hw := (le_div_iff₀ (show 0 < C+1 by linarith)).mp
      (show u ≤ ε/2/(C+1) from min_le_right _ _)
    linarith only [hw,hu]
  refine ⟨r,B,u,hp,hB,hu,hu',hL,?_⟩
  filter_upwards [eventually_all.mpr (fun i => late P (G.f i) hu B),
    eventually_all.mpr (fun i => late_head P (G.f i) B),
    (Group.tendsto_charge S G.f).eventually
      (gt_mem_nhds (show 0 < ε/2 by linarith))] with T hl hh ht
  refine ⟨hu,hu',hr,hl,hh,?_⟩
  unfold C at ha
  linarith only [ha,ht]

end Blueprint
end Erdos137.Relative.Multiplex.Bracket
#print axioms Erdos137.Relative.Multiplex.Bracket.Blueprint.prepare
#print axioms Erdos137.Relative.Multiplex.Bracket.Blueprint.budget
#print axioms Erdos137.Relative.Multiplex.Bracket.Blueprint.edge
