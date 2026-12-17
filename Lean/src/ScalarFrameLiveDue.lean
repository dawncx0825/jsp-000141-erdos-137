import ScalarFrameLive

namespace Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {W : World L} {K I J Y : Type} [Field K] [NumberField K]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {p : Nat.Primes} {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) {s : Jets.Slot p K} {g : Strip b} {n : ℕ}
  (M : I → Coordinates n J → 𝓞 K) (o : Option J → ℕ)
  (Φ : (I ⊕ Coordinates n J → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))

def serial (i : FeeIndex I n J) : Y → 𝓞 K :=
  Φ (pureMatrix M (arrange (pureKey I n o) i))

def sample (x : W.Val (fun _ => Y)) :
    (I ⊕ Coordinates n J → 𝓞 K) →ₗ[𝓞 K] W.Val (fun _ => 𝓞 K) where
  toFun r l w := Φ r (x l w)
  map_add' _ _ := by funext l w; simp
  map_smul' _ _ := by funext l w; simp

theorem actual_due (i : FeeIndex I n J) (q : I → ℕ) (N : ℕ)
    (r : FeeIndex I n J → ℕ) (hr : Due M o q N p.val b.n r)
    (hs : s.1 ≤ b.shifts) (hN : 2*N ≤ b.n)
    {t : ℝ} (ht : 0 ≤ t) (hg : g.Ceil t) (x : W.Val (fun _ => Y))
    (hp : ∀ j < i, W.HasTapMod c t 0 (fun l w => serial M o Φ j (x l w)))
    (hm : ∀ a : I, 0 < q a → 2*q a ≤ b.n ∧
      actual T W c s g (q a) (fun l w => Φ (Pi.single (.inl a) 1) (x l w)))
    (hk : 0 < r i) :
    actual T W c s g (r i) (fun l w => serial M o Φ i (x l w)) := by
  refine actual_transmit T (sample Φ x)
    (fun j => pureMatrix M (arrange (pureKey I n o) j))
    (outerOrder (Coordinates n J) q) i hs hN ht hg hp ?_ hk (hr i).1 ((hr i).2.2 hk)
  rintro (a|a) ha
  · exact hm a ha
  · exact False.elim ((Nat.lt_irrefl 0) ha)

end
end Erdos137.Scalar.Frame.Polar
