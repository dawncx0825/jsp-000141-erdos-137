import PriceSink
namespace Erdos137.Price.Vol
open Matrix Finset
open scoped Classical
noncomputable section
variable {E I J : Type} [Field E] [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]
    {A B C D : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Fintype (C i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (B i)]
    [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (D i)]
    (f g : I → Prop) [DecidablePred f] [DecidablePred g]
    (X : ∀ i, Matrix (A i) (B i) E) (L : ∀ i, A i → E)
    (Y : ∀ i, Matrix (C i) (D i) E) (R : ∀ i, C i → E)
    (M : Matrix I (J ⊕ I) E)

def net := fromBlocks (blockDiagonal' X) (bank L * M * bypass R J) 0 (free Y J)

theorem net_vol (hx : ∀ i, Vol (fromCols (X i) (singleCol f L i)) 1)
    (hy : ∀ i, Vol (fromCols (Y i) (singleCol g R i)) 1) {z : E}
    (hm : Vol (M.submatrix (fun i : Subtype f => i.val) (incMain g J)) z) :
    Vol (net X L Y R M) z := by
  obtain ⟨P,hP⟩ := dormant f X L hx
  obtain ⟨Q,hQ⟩ := sink_extra g Y R J hy
  simpa only [one_mul,mul_one,net] using ignore _ _ M _ _ P Q hP hQ
    (gathered f X L hx) hm (sink g Y R J hy)

end
end Erdos137.Price.Vol
#print axioms Erdos137.Price.Vol.net_vol
