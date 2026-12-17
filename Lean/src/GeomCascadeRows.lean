import GeomCascadeTransport
import GeomCascadeColumn

/- A concrete local matrix transmission theorem. The scalar columns
   can be grouped without independence assumptions on their values.
   The input demand is the maximum of the paid and the available
   profiles, not the sum of separate requests by row. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter Finset Sensor
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [L.WindowLaws] {X : L.ι → Type}
  [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} {n : ℕ} {I : Type} [Fintype I]
  {a B u : ℝ} {c : Cut}

abbrev signal (L : ScaledModel v κ) (X : L.ι → Type) := ∀ j, X j → L.R j

def layer (A : ∀ k, Env (X k)) (c : Cut) (a : ℝ) (F : I → ℝ → ℝ)
    (x : I → signal L X) : Read L.series A :=
  univ.sup fun i => (L.view c .id a (F i)).read (x i)

def typed (A : ∀ k, Env (X k)) (c : Cut) (x : I → signal L X) :=
  ∀ i, ∀ᶠ k in L.U, (A k).Typed c.I (x i k)

omit [L.WindowLaws] in
theorem sees_layer {W : World L.series} {y : W.Val X} {F : I → ℝ → ℝ}
    {x : I → signal L X} (hx : typed A c x) :
    W.Sees (layer A c a F x) y ↔ W.Assigns A y ∧
      ∀ i, W.Has (L.view c .id a (F i)) (fun j w => x i j (y j w)) := by
  rw [layer, World.sees_finset_sup]
  simp only [mem_univ, forall_true_left, World.sees_read (hx _)]
  constructor
  · exact fun h => ⟨h.1, fun i => (h.2 i).2⟩
  · exact fun h => ⟨h.1, fun i => ⟨h.1, h.2 i⟩⟩

theorem rows {R : Read L.series A} {x y z : I → signal L X}
    (hx : typed A c x) (hy : typed A c y) (hz : typed A c z)
    {F G H : I → ℝ → ℝ} (hf : ∀ i, Radial a (F i)) (hg : ∀ i, Radial a (G i))
    (hh : ∀ i, Radial a (H i)) (localInput : layer A c a H y ≤ R)
    {J : I → I → Type} [∀ i k, Fintype (J i k)]
    (m : ∀ i k, J i k → ∀ j, L.R j) (s : ∀ i k, J i k → ℝ)
    (hm : ∀ i k t, L.Val (m i k t) (s i k t))
    (hs : ∀ i k t r, 0 < r → H i r - s i k t / r ≤ max (F k r) (G k r))
    (he : ∀ i, ∀ᶠ j in L.U, ∀ w, z i j w = y i j w + ∑ k, ∑ t, m i k t j * x k j w) :
    layer A c a H z ≤ R ⊔ layer A c a G x ⊔ layer A c a F x := by
  refine Read.le_iff.mpr ?_
  intro W w hw
  obtain ⟨h₁,h₂⟩ := World.sees_sup.mp hw
  obtain ⟨h₀,h₃⟩ := World.sees_sup.mp h₁
  have hg' := (sees_layer hx).mp h₃
  have hf' := (sees_layer hx).mp h₂
  have hy' := (sees_layer hy).mp (h₀.mono localInput)
  refine (sees_layer hz).mpr ⟨h₀.assigns, fun i => ?_⟩
  have hfg (k) : W.Has (L.view c .id a (fun r => max (F k r) (G k r)))
      (fun j w' => x k j (w j w')) := by
    rw [← L.view_sup (hf k) (hg k)]
    exact World.has_sup.mpr ⟨hf'.2 k, hg'.2 k⟩
  have h := hear_row (fun k => (hf k).sup (hg k)) (hh i) _ hfg _ (hy'.2 i)
    (m i) (s i) (hm i) (hs i)
  refine h.congr ?_
  filter_upwards [he i] with j hj
  funext w'
  simp [hj]

end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.rows
