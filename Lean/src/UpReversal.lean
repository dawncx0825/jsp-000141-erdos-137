import UpCorner

namespace Erdos137.Up
open Finset
open scoped Classical
noncomputable section
variable {G J : Type} [Fintype G] [Fintype J]

theorem paired_sum (a : J → G) (ha : Function.Injective a)
    (c : G → G) (hc : Function.Involutive c)
    (p : J → J) (hp : ∀ j, a (p j) = c (a j))
    (W : G → G → ℝ) (V H : J → J → ℝ)
    (hz : ∀ x y, x ∉ Set.range a → y ∉ Set.range a → W x y = 0)
    (he : ∀ i j, W (a i) (a j) = V i j + H i j + H j i) :
    (∑ g, W (c g) g)/2 =
    (∑ j, V j (p j)/2) + ∑ j, H j (p j) := by
  have hi : Function.Involutive p := by
    intro j
    apply ha
    rw [hp,hp,hc (a j)]
  have hz' (g : G) (hg : g ∉ Set.range a) : W (c g) g = 0 := by
    refine hz _ _ ?_ hg
    rintro ⟨j,hj⟩
    exact hg ⟨p j,by rw [hp,hj,hc g]⟩
  have h := Fintype.sum_of_injective a ha (fun j => W (a (p j)) (a j))
    (fun g => W (c g) g) hz' (fun j => by rw [hp])
  have hr (f : J → J → ℝ) : (∑ j, f (p j) j) = ∑ j, f j (p j) := by
    have h' := Equiv.sum_comp (Function.Involutive.toPerm p hi) (fun j => f j (p j))
    change (∑ j, f (p j) (p (p j))) = _ at h'
    simp only [hi _] at h'
    exact h'
  rw [← h]
  simp only [he,sum_add_distrib,hr V,hr H,← sum_div]
  ring

end
end Erdos137.Up
#print axioms Erdos137.Up.paired_sum
