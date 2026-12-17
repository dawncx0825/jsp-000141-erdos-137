import UpTensorJoinRaw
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
    (hc : L.Charges k base ρ)

def LowerStart (ζ : ℝ) : Prop :=
  ∀ l, -ζ ≤ Packets.error W (L.family k base (fun _ => none)) l (C.slope (k l)) (top/2)

def marker (a : History G σ) : Test K (L.family k base a).A := (L.snapshot a).marker

structure Upper (ε : ℝ) (a : History G σ) : Prop where
  low : ∀ l, W.C.cost ((L.family k base a).T l) / scale G n b L.ω ≤
    base a + (L.snapshot a).base / scale G n b L.ω + top * Packets.prefixRate K (k l) + ε
  high : W.C.cost ((L.marker k base a) + (L.family k base a).modular top 0) /
    scale G n b L.ω ≤ base a + (L.snapshot a).base / scale G n b L.ω + top * C.slope 1 + ε

set_option maxHeartbeats 1600000 in
include hc in
theorem uniform (hρ : 0 ≤ ρ) (hζ : 0 ≤ ζ) (ht : 0 < top)
    (initial : L.LowerStart k base W C ζ) (i : ℕ) (hi : i ≤ G) (a : History G σ)
    (ha : Filled i a) (u : L.Upper k base W C ε a) (l : Λ) {y : ℝ} (hy : y ∈ Set.Icc 0 top) :
    |Packets.error W (L.family k base a) l (C.slope (k l)) y| ≤ ε + 2*(ζ+G*ρ) := by
  have hp (l : Λ) : (L.family k base a).base l = base a + (L.snapshot a).base /
      scale G n b L.ω + top * Packets.prefixRate K (k l) := by
    change (L.snapshot a).base / scale G n b L.ω + (base a + _) = _
    ring
  have h := Packets.endpoints W (L.family k base a) l top C k (L.snapshot a).marker
    _ ε (shape L.c L.hc (L.snapshot a) k top L.ω (fun l => base a + top * Packets.prefixRate K (k l))) hp
    (fun m => by rw [hp]; exact u.low m) u.high
  exact L.full_interval k base W hc l _ ht hρ hζ i hi a ha h.1 h.2 (initial l) hy

set_option maxHeartbeats 2500000 in
include hc in
theorem choose (hρ : 0 ≤ ρ) (hζ : 0 ≤ ζ)
    (initial : L.LowerStart k base W C ζ)
    (upper : ∀ i ≤ G, ∀ a, Filled i a → L.Upper k base W C ε a)
    (mass : ∀ u, (L.c u).J.mass = L.ω)
    (data : ∀ i ≤ G, ∀ a, Filled i a → L.Input k base C s a)
    (hH : 0 < H) (hg : 1 ≤ (g:ℝ)) (hG : G = g^8)
    (hcap : (G:ℝ)*H ≤ cap) (hcap' : 2*H*((g:ℝ)^2)^3 ≤ cap)
    (hD : 2*H*((g:ℝ)^2)^3 ≤ D) (ht : D+G*H+2*H*((g:ℝ)^2)^3 ≤ top)
    (hgap : 2 * remainder H ((g:ℝ)^2) cap (overhead K) 0 (ε + 2*(ζ+G*ρ)) < (G:ℝ)*η) :
    ∃ p : Fin G, ∃ x : State K σ G n, Valid B H p.val x ∧
      ∀ ξ Δ, Extension (child B H) State.step (C.rates k) (pay (L.family k base) W) D p.val x ξ Δ →
        (𝔼 l, Δ l) ≤ (n:ℝ)*(η+ρ) + ξ := by
  have htop : 0 < top := by
    have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
    exact lt_of_lt_of_le (by positivity) ht

  have hr : 0 ≤ overhead K :=
    sum_nonneg fun _ _ => add_nonneg (log_nonneg (by norm_num)) (by norm_num)
  have hy : 1 ≤ (g:ℝ)^2 := one_le_pow₀ hg
  have hdtop : D+G*H ≤ top := (le_add_of_nonneg_right (by positivity)).trans ht
  obtain ⟨p,x,hx,_,he⟩ := selected (L.family k base) W C k s.hB hH hg hG hcap hcap' hr
    (fun i hi x hx l => sweep_bounds C k (L.family k base) W s hx
      ⟨L.raw k base C s x.history mass (data i hi x.history hx.used),
        fun l _ hs => L.uniform k base W C hc hρ hζ htop initial i hi x.history hx.used
          (upper i hi x.history hx.used) l hs⟩ l hH hy hD ht)
    (L.compare_all k base W hc hdtop) hgap
  exact ⟨p,x,hx,by simpa using he⟩

end Plan
end
end Erdos137.Calibration.Edge.Joint
open Erdos137.Calibration.Edge.Joint
#print axioms Plan.uniform
#print axioms Plan.choose
