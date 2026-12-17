import UpTensorLetterLevel
import UpTensorLetterRate
import UpChebEdgeLane
namespace Erdos137.Calibration.Edge
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar Erdos137.Price
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ α β : Type} [Field K] [NumberField K] {G n b : ℕ}
    [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    (C : Menu K α β σ G n) (k : Λ → ℕ)
    (P : History G σ → Packets K Λ G n b) (W : WindowPrice.System K)

structure SweepScale (B top cap : ℝ) where
  v : FinPlace K
  Npos : 1 ≤ C.N
  hB : 1 ≤ B
  prime : (2*B)^(3^n*Module.finrank ℚ K) < v.resPrime.val
  disc : v.abv (discr K) = 1
  short : C.R.envelope.hi ≤ v.resPrime.val * C.R.envelope.lo
  y : ModO K (v.resPrime.val^C.N) → 𝓞 K
  lift : ∀ x, modO _ (y x) = x
  cop : ∀ l, (k l).Coprime v.resPrime.val
  kpos : ∀ l, 0 < k l
  D : Fin G → ℝ
  pos : ∀ i, 0 < D i
  noise : ℝ
  basic : 1 ≤ noise
  small : ∀ (τ : K →+* ℂ) z, ‖τ (y z)‖ ≤ noise
  wide : ∀ τ i j, invCap K n B * (n * D i) ≤ Real.exp (C.weight τ i j)
  room : ∀ l τ, noise * k l ≤ C.r τ * ∏ i, D i
  price : ∀ l, C.priceCap D (k l) ≤ cap
  top_pos : 0 ≤ top

variable {B H top cap δ : ℝ}

structure RawPacket (s : SweepScale C k B top cap) (a : History G σ) where
  pure : ∀ l, ((P a).T l).Pure
  mass : ∀ u, ((P a).c u).J.mass = (P a).ω
  pos : 0 < (P a).ω
  X : (Fin G → Fin n) → Type
  [fin : ∀ j, Fintype (X j)]
  [ne : ∀ j, Nonempty (X j)]
  e : (P a).Y ≃ ∀ j, X j
  z : Fin b → ∀ j, X j → 𝓞 K
  value : ∀ u j x, datum (m:=fun _ : Fin G => n) ((P a).Φ u) j x = z u j (e x j)
  small : ∀ u (τ : K →+* ℂ) j t, ‖τ (z u j t)‖ ≤
    size (m:=fun _ : Fin G => n) C.r (C.scale a) τ j / 2
  emits : ∀ l κ, 0 < κ → ∀ L : ScaledModel s.v κ, ∀ V : World L.series, ∀ x,
    V.Sees (((P a).T l).read L) x → ∀ u, ∀ t ∈ Set.Icc 0 top, ∀ q ∈ C.R.U,
      ∀ r ∈ C.R.slots q, ∀ j : Fin G → Fin n, 0 < (C.ledger a).q q r (j (C.R.pos q)) →
      Cold.Emits L V (C.R.τ q r) ((P a).c u).J
        (Cold.physical s.v.resPrime (C.R.shift q) (C.R.D q r))
        ((C.ledger a).q q r (j (C.R.pos q))) t
        (fun t w => datum (m:=fun _ : Fin G => n) ((P a).Φ u) j (x t w))
  taps : ∀ l κ, 0 < κ → ∀ L : ScaledModel s.v κ, ∀ V : World L.series, ∀ x,
    V.Sees (((P a).T l).read L) x → ∀ u j, V.HasTapMod ((P a).c u) top (k l)
      (fun t w => datum (m:=fun _ : Fin G => n) ((P a).Φ u) j (x t w))
 
attribute [instance] RawPacket.fin RawPacket.ne

structure PacketData (s : SweepScale C k B top cap) (a : History G σ) (δ : ℝ)
    extends RawPacket C k P s a where
  uniform : ∀ l t, t ∈ Set.Icc 0 top →
    |W.C.cost (plain (m:=fun _ : Fin G => n) (P a).c (P a).Φ (P a).typed ((P a).T l) t) /
      (b * (Fintype.card (Fin G → Fin n):ℝ) * (P a).ω) -
      (P a).base l - t * C.slope (k l)| ≤ δ



variable (s : SweepScale C k B top cap)

set_option maxHeartbeats 2000000 in
theorem sweep_bounds {i : ℕ} {x : State K σ G n}
    (hx : Valid B H i x) (p : PacketData C k P W s x.history δ)
    (l : Λ) {D y : ℝ} (hH : 0 < H) (hy : 1 ≤ y)
    (hD : 2*H*y^3 ≤ D) (ht : D+G*H+2*H*y^3 ≤ top) :
    Bounds D x.step (C.rates k x l) (pay P W x l) H y cap (overhead K) 0 δ := by
  let a := x.history
  have hu := fun i => (hx.test i).unit
  have hm := fun i => (hx.test i).small
  have hsound : Sound (m:=fun _ => n) x.mat (C.ledger a) C.N s.v B :=
    ⟨hu,s.hB,hm,fun _ => s.prime,s.disc,s.short,C.order a⟩
  have hwide := tensor_lower (m:=fun _ => n) x.mat (C.scale a) hu s.hB hm
    (C.scale_pos a) C.r C.pos s.D (fun i => (s.pos i).le) (C.wide a s.D s.wide) (s.room l)
  have hbound := C.expected_bound a x.mat s.D hu s.hB hm s.pos s.wide (k l)
  dsimp only [pay, Menu.rates]
  have eq : (fun a b : Fin G => Classical.propDecidable (a = b)) = instDecidableEqFin G := Subsingleton.elim _ _
  refine clip_ready D x.step _ _ (fun i => (hx.test i).box.2) (fun i => (hx.test i).box.1)
    (fun j => (hbound j).trans (s.price l))
    (measured_mono (m:=fun _ => n) x.mat (P a).c (P a).Φ (P a).typed ((P a).T l)
      W p.pos ((P a).base l)) hH hy hD (by simpa using ht) ?_ ?_
  · intro t ht'
    unfold discrepancy measured
    rw [eq]
    rw [uniform_cost (m:=fun _ => n) x.mat (P a).c (P a).Φ (P a).typed ((P a).T l) W hu,
      common_price x.mat (C.ledger a) C.N C.r (C.scale a) (k l) hu C.pos
        (C.scale_pos a) (C.order a), C.original_mean a]
    exact p.uniform l t ht'
  intro d u hd hdu htop ha
  rw [eq]
  refine pack_sweep (m:=fun _ => n) x.mat (C.ledger a) C.N (P a).c (P a).Φ (P a).typed
    ((P a).T l) W s.Npos hsound (p.pure l) d u hd hdu ha s.y s.lift (s.cop l) (s.kpos l)
    s.basic s.small C.r (C.scale a) C.pos (C.scale_pos a) (D:=p.X) p.e p.z p.value p.small
    hwide ?_ ?_ p.mass p.pos (NeZero.pos _) ((P a).base l)
  · exact fun κ hk L V z hz j i => p.emits l κ hk L V z hz j (u i)
      ⟨(hd i).trans (hdu i), htop i⟩
  exact fun κ hk L V z hz j i w => (p.taps l κ hk L V z hz j w).mono (htop i)

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.sweep_bounds
