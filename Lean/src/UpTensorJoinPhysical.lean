import UpTensorJoinCover
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Real
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] {G n b : ℕ} {J : Sector}
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar Erdos137.Price
namespace Plan
variable {top ρ : ℝ} (L : Plan K σ G n b top)
    (k : Λ → ℕ) (base : History G σ → ℝ)
    [Profiles] [IsGalois ℚ K] [NeZero b] [NeZero n] (W : WindowPrice.System K)


variable {α β : Type} {B cap H D ε ζ η : ℝ} {g : ℕ}
    [Fintype Λ] [Nonempty Λ]
    (C : Menu K α β σ G n) (s : SweepScale C k B top cap)
structure Coordinates (a : History G σ) where
  X : (Fin G → Fin n) → Type
  [fin : ∀ j, Fintype (X j)]
  [ne : ∀ j, Nonempty (X j)]
  e : (L.snapshot a).Ω ≃ ∀ j, X j
  z : Fin b → ∀ j, X j → 𝓞 K
  value : ∀ u j x, (L.snapshot a).value x j u = z u j (e x j)
  small : ∀ u (τ : K →+* ℂ) j t, ‖τ (z u j t)‖ ≤
    size (m:=fun _ : Fin G => n) C.r (C.scale a) τ j / 2

attribute [instance] Coordinates.fin Coordinates.ne

def AllMarks (a : History G σ) :=
  ∀ q ∈ C.R.U, ∀ r ∈ C.R.slots q, ∀ j : Fin G → Fin n,
    0 < (C.ledger a).q q r (j (C.R.pos q)) →
    Nonempty (L.Cover a j (C.R.τ q r)
      (Cold.physical s.v.resPrime (C.R.shift q) (C.R.D q r))
      ((C.ledger a).q q r (j (C.R.pos q))))

set_option maxHeartbeats 1500000 in
def from_marks (a : History G σ) (hc : ∀ u, (L.c u).J = L.J)
    (h : L.Coordinates C a) (hm : L.AllMarks k C s a) : L.Input k base C s a where
  X := h.X
  e := h.e
  z := h.z
  value := h.value
  small := h.small
  emits := by
    intro l κ hk M V x hx u t ht q hq r hr j hj
    rw [hc]
    exact Cover.emits L (hm q hq r hr j hj).some u ht.2
      (L.marker_seen k base l (M:=M) (V:=V) (a:=a) hx)

set_option maxHeartbeats 2500000 in
theorem choose_physical {m j N : ℕ} (hρ : 0 ≤ ρ) (hζ : 0 ≤ ζ)
    (initial : L.LowerStart k base W C ζ)
    (upper : ∀ i ≤ G, ∀ a, Filled i a → L.Upper k base W C ε a)
    (hc : ∀ u, (L.c u).J = L.J) (mass : L.J.mass = L.ω)
    (coordinates : ∀ i ≤ G, ∀ a, Filled i a → L.Coordinates C a)
    (marks : ∀ i ≤ G, ∀ a, Filled i a → L.AllMarks k C s a)
    (clock : ClockOK G m j) (hω : L.ω = angular G)
    (powers : ∀ l, ∃ i : ℕ, k l ∣ N^i)
    (cop : ∀ r z, ∀ u ∈ L.ds r z, ¬ u.v.resPrime.val ∣ N)
    (windows : ∀ r a, Filled r.val a → ∀ z,
      Windows L.init (L.instructions (Function.update a r (some z))) G)
    (physical : ∀ r a, Filled r.val a → ∀ z,
      Physical L.init (L.instructions (Function.update a r (some z))) L.F G ((G:ℝ)^m))
    (cost : ∀ r a, Filled r.val a → ∀ z,
      1/(G:ℝ)^j ≤ ρ + base a - base (Function.update a r (some z)))
    (hH : 0 < H) (hg : 1 ≤ (g:ℝ)) (hG : G = g^8)
    (hcap : (G:ℝ)*H ≤ cap) (hcap' : 2*H*((g:ℝ)^2)^3 ≤ cap)
    (hD : 2*H*((g:ℝ)^2)^3 ≤ D) (ht : D+G*H+2*H*((g:ℝ)^2)^3 ≤ top)
    (hgap : 2 * remainder H ((g:ℝ)^2) cap (overhead K) 0 (ε + 2*(ζ+G*ρ)) < (G:ℝ)*η) :
    ∃ p : Fin G, ∃ x : State K σ G n, Valid B H p.val x ∧
      ∀ ξ Δ, Extension (child B H) State.step (C.rates k) (pay (L.family k base) W) D p.val x ξ Δ →
        (𝔼 l, Δ l) ≤ (n:ℝ)*(η+ρ) + ξ := by

  exact L.choose k base W C s (L.charges_physical k base clock hω powers cop windows physical cost)
    hρ hζ initial upper (fun u => by rw [hc]; exact mass)
    (fun i hi a ha => L.from_marks k base C s a hc (coordinates i hi a ha) (marks i hi a ha))
    hH hg hG hcap hcap' hD ht hgap
end Plan
end
end Erdos137.Calibration.Edge.Joint
open Erdos137.Calibration.Edge.Joint
#print axioms Plan.from_marks
#print axioms Plan.choose_physical
