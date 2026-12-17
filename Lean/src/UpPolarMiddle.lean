import UpPolarLevels
namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b)
  {X : Type} [Finite X] [Nonempty X] {A₀ : Env X}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}
  {κ H : ℝ} {B D : Band} (C : Chart b κ B H)
  {t d e m : ℝ}


open Erdos137.Scalar.Frame.Clear
variable {n : ℕ} {o : ℝ} {r : ℕ → ℝ} {k : ℕ} {i : Fin n}
  {W : World L} (M R₀ : Matrix (Fin n) (Fin n) (𝓞 K)) {a : Fin n → 𝓞 K}
  {F R : Read L (fun _ => A₀.prod A)} {V : Read L (fun _ => A)}
  (Φ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  (Ψ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))


variable [Fact (¬ CountableInterFilter u.toFilter)]
theorem rows_interp (hd : DepthRange o H r) (hm : M.det ≠ 0)
    (hl : R₀.IsLowerTriangular) (hr : R₀.det ≠ 0)
    (hf : ∀ a, A.Typed c.I (Φ a)) (hg : ∀ a, A.Typed c.I (Ψ a)) :
    Read.Interp (1/2) (frontRows M Φ Ψ L A c o r)
      (rearRows (R₀*M) Φ Ψ L A c o r) (middleRows Φ Ψ L A c (mid o r)) := by
  let f := fun i : Fin n => o+r (i.val+1)
  let z := fun _ : Fin n => mid o r
  have hi := level_interp (L:=L) (t:=1/2) (d:=f) (e:=back o r) (z:=z)
    (pair_typed (R₀*M) Φ Ψ hf hg) (fun i => by unfold z mid f back;ring)
  have hj := level_interp (L:=L) (c:=c) (t:=1/2) (d:=fun _ => o+r 0) (e:=fun _ => o)
    (z:=z) (fun j => hg (basis j)) (fun _ => by unfold z mid;ring)
  refine (hi.sup hj).mono ?_ le_rfl ?_
  · refine sup_le ((level_le (pair_typed (R₀*M) Φ Ψ hf hg)).mpr ?_) le_sup_right
    intro j W x hx
    obtain ⟨hp,hy⟩ := World.sees_sup.mp hx
    have h₁ := tap_first M R₀ (viewMap Φ (W:=W) x) hd hl
      (fun l => ((World.sees_tapMod (hf (M l))).mp
        ((World.sees_finset_sup.mp hp).2 l (mem_univ _))).2) j
    have h₂ := ((World.sees_tapMod (hg (basis j))).mp
      ((World.sees_finset_sup.mp hy).2 j (mem_univ _))).2
    exact h₁.add (h₂.mono (add_le_add le_rfl (hd.order (Nat.zero_le _))))
  refine sup_le ((level_le (fun i => hf (basis i))).mpr ?_) le_sup_right
  intro j W x hx
  obtain ⟨hp,hy⟩ := World.sees_sup.mp hx
  have hn : (R₀*M).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hr hm
  refine tap_recover (R₀*M) (viewMap Φ (W:=W) x) hn (fun l => ?_) j
  have h₁ := ((World.sees_tapMod (pair_typed (R₀*M) Φ Ψ hf hg l)).mp
    ((World.sees_finset_sup.mp hp).2 l (mem_univ _))).2
  have h₂ := ((World.sees_tapMod (hg (basis l))).mp
    ((World.sees_finset_sup.mp hy).2 l (mem_univ _))).2
  exact (h₁.sub h₂).congr (.of_forall fun a => funext fun w => by simp [coupleRows,viewMap])

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.rows_interp
