import GeomCascadePath
import OAI.NumberTheory.Beal.Profile.Hinge
import OAI.NumberTheory.Beal.ProbeCalculus.TensorAction

/- At floor zero and on the full cut, the requested readings realize
   precisely the joint power body used by the Hermite deformation. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter Finset Sensor
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [L.WindowLaws] [Bose] {X : L.ι → Type}
  [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {n : ℕ} {I : Type} [Fintype I]
  {B u : ℝ} {c : Sector}

omit [Bose] in
theorem query (z : Column (n+1) 0 u B) (h : z.H * z.r₀ ≤ z.d 0 + z.δ 0)
    (r : ℝ) (hr : 0 < r) :
    z.F 0 r = max 0 (z.H - (z.d 0 + z.δ 0)/r) := by
  rw [Column.F]
  rcases lt_or_ge r z.r₀ with h'|h'
  · have hs : 0 ≤ z.d 0 + z.δ 0 := z.score 0 (by omega)
    have h₁ := (le_div_iff₀ z.pos).mpr h
    have h₂ := h₁.trans (div_le_div_of_nonneg_left hs hr h'.le)
    rw [z.low 0 (by omega) r hr h', max_eq_left (sub_le_self _ (div_nonneg hs hr.le)),
      max_eq_left (sub_nonpos.mpr h₂)]
  · rw [z.top r h']

theorem realizes_one (z : Column (n+1) 0 u B)
    (hp : 0 < z.d 0 + z.δ 0) (h : z.H * z.r₀ ≤ z.d 0 + z.δ 0)
    {x : signal L X} (ht : ∀ᶠ j in L.U, (A j).Typed c (x j))
    (y : ∀ j, X j → L.B) (g : L.I → L.B)
    (hg : ∀ᶠ i in L.u, (L.lab i).av (g i) = Real.exp (-((z.d 0 + z.δ 0) / L.b i)))
    (hy : ∀ᶠ j in L.U, (A j).Typed c (y j) ∧
      ∀ w, y j w ∈ (L.lab j.1).S j.2 ∧ L.red j (y j w) = x j w) :
    ((L.view (.full c) .id 0 (z.F 0)).read x : Read L.series A).Realizes
      (fun j => (Leg.power (L.series.lab j) (fun w => g j.1 * y j w)).atSite (up z.H)) := by
  have he : ∀ᶠ j in L.U, x j = fun w => L.red j (y j w) :=
    hy.mono fun _ hy => funext fun w => (hy.2 w).2.symm
  rw [L.view_full, L.win_congr (z.radial_F 0 (by omega)) (Radial.hinge 0 z.H hp)
    (query z h)]
  erw [Probe.read_congr ht he]
  exact L.realizes_hinge hp hg (hy.mono fun _ h' => ⟨h'.1,fun w => (h'.2 w).1⟩)

omit [Bose] in
private theorem same_site {D : PriceModel} {Y : Type} [Finite Y]
    (M : I → Leg D Y) (H : Plane) :
    (∑ i, M i).atSite H = ∑ i, (M i).atSite H := by
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, Leg.atSite_add, ih]

theorem realizes_layer (z : I → Column (n+1) 0 u B)
    (hp : ∀ i, 0 < (z i).d 0 + (z i).δ 0)
    (h : ∀ i, (z i).H * (z i).r₀ ≤ (z i).d 0 + (z i).δ 0)
    {H : ℝ} (hh : ∀ i, (z i).H = H)
    {x : I → signal L X} (ht : typed A (.full c) x)
    (y : I → ∀ j, X j → L.B) (g : I → L.I → L.B)
    (hg : ∀ i, ∀ᶠ k in L.u, (L.lab k).av (g i k) =
      Real.exp (-(((z i).d 0 + (z i).δ 0) / L.b k)))
    (hy : ∀ i, ∀ᶠ j in L.U, (A j).Typed c (y i j) ∧
      ∀ w, y i j w ∈ (L.lab j.1).S j.2 ∧ L.red j (y i j w) = x i j w) :
    (layer A (.full c) 0 (fun i => (z i).F 0) x).Realizes
      (fun j => (∑ i, Leg.power (L.series.lab j) (fun w => g i j.1 * y i j w)).atSite (up H)) := by
  have h₁ := Read.realizes_finset_sup (d := univ) (fun i _ =>
    realizes_one (z i) (hp i) (h i) (ht i) (y i) (g i) (hg i) (hy i))
  exact h₁.congr (Eventually.of_forall fun j => by simp only [hh, same_site])

end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.realizes_layer
