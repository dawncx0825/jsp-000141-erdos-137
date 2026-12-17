import UpPolarActivation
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
  {J : Fin n → Fin n → 𝓞 K} {a : Fin n → 𝓞 K}
  {F R : Read L (fun _ => A₀.prod A)} {V : Read L (fun _ => A)}
  (Φ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (X → 𝓞 K))
  (Ψ : (Fin n → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))


def ExactAt (V : Read L (fun _ => A)) (c : Cut) (t : ℝ) (f : Y → 𝓞 K) :=
  ∀ W : World L, ∀ x, W.Sees V x → W.HasTapMod c t 0 (fun l z => f (x l z))

theorem match_attached (s : Jets.Slot p K) (hs : s.1 ≤ b.shifts)
    {q : Fin n → ℕ} {l : ℕ}
    (h : Match J (selectors K q l) r p.val b.n i a k)
    (hd : DepthRange o H r) (hD : D ≤ B)
    (hf : ∀ v, A₀.Typed c.J (Φ v)) (hg : ∀ v, A.Typed c.J (Ψ v))
    (hp : ∀ j : Fin n, ExactAt F c (o+r (j.val+1)) (fun z => Φ (J j) z.1))
    (hy : ∀ j, ExactAt F c (o+r 0) (fun z => Ψ (basis j) z.2))
    (hm : ∀ W : World L, ∀ x, W.Sees F x → ∀ j, l ≤ q j → 2*q j ≤ b.n ∧
      actual T W c s (C.rect D (o+r 0)) (q j) (fun t z => Φ (basis j) (x t z).1))
    (hr : ∀ j, ExactAt R c (back o r j) (coupled (Φ (J j)) (Ψ (basis j))))
    (hv : ∀ j, ExactAt V c (mid o r) (Ψ (basis j))) :
    Attached F R V (fun x => ray T C c D s l A (Ψ a) (mid o r+x*heightGain r k i)) := by
  have ht := coupled_typed c (hf (combine J a)) (hg a)
  refine ⟨_,_,_,ray_cross T C c D s l hD (hf (combine J a)) (hg a)
    (hd.go k) (hd.rev i) hd.middle depths_equal,?_,?_,?_⟩
  · refine ray_le T C s l ht (hd.go k).1 fun W x hx => ?_
    let φ := viewMap Φ (W:=W) (fun t z => (x t z).1)
    let ψ := viewMap Ψ (W:=W) (fun t z => (x t z).2)
    refine forward T J φ ψ h hs (hd.go k).1 (C.wants (hd.go k).1).1 ?_ ?_ ?_
    · exact fun j hj => (hp j W x hx).mono (add_le_add le_rfl (hd.order hj))
    · exact fun j => (hy j W x hx).mono (add_le_add le_rfl (hd.order (Nat.zero_le _)))
    intro j hj
    obtain ⟨hq,hh⟩ := hm W x hx j hj
    exact ⟨hq,World.Supplies.mono hh (pull_mono T.lit
      (T.jet_mono _ _ _ (C.mono le_rfl (hd.go k).1 (add_le_add le_rfl (hd.order (Nat.zero_le _))))))⟩
  · refine ray_le T C s l ht (hd.rev i).1 fun W x hx => ?_
    let φ := viewMap Φ (W:=W) (fun t z => (x t z).1)
    let ψ := viewMap Ψ (W:=W) (fun t z => (x t z).2)
    have hu : W.HasTapMod c (back o r i) 0 (paired J φ ψ a) := by
      refine later_reads _ h.1 fun j hj => ?_
      rw [paired, LinearMap.add_apply,LinearMap.comp_apply, basis, combine_one]
      exact (hr j W x hx).mono (add_le_add le_rfl (sub_le_sub_left (hd.order (Nat.succ_le_succ hj)) _))
    exact hu.hasResidue_exact ((T.ceil_jet c.J s l (C.wants (hd.rev i).1).1).pull (hd.rev i).1 T.lit)
  simp only [zero_mul,add_zero]
  refine ray_le T C s l (hg _) hd.middle.1 fun W x hx => ?_
  have hu := tap_sum (viewMap Ψ (W:=W) x) a (fun j _ => hv j W x hx)
  exact hu.hasResidue_exact ((T.ceil_jet c.J s l (C.wants hd.middle.1).1).pull hd.middle.1 T.lit)

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.match_attached

