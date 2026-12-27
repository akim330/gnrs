module

public import Proofs.Combinatorics.GNRSDiscTorso
public import Proofs.Combinatorics.GNRSFlatTarget

/-!
# Projecting connected sets onto a torso

Follow ordinary edges while recording the last visited retained
vertex. Each excursion outside the retained set gives a single edge
of the torso when it returns. In particular a cross in the original
graph projects to a cross of the retained endpoints.
-/

@[expose] public section

namespace GNRS.Flat
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {H K A : Set V}

/-- Connectivity survives intersection with K in the torso, provided
that the intersection is nonempty. -/
theorem shadow (sub : A ⊆ H) (conn : (G.induce A).Connected)
    (meet : (A ∩ K).Nonempty) : ((torso G (H \ K)).induce (A ∩ K)).Connected := by
  obtain ⟨x,hx⟩ := meet
  let T := torso G (H \ K)
  let seen (y) := Via T (A ∩ K) x y
  let ok (y) := seen y ∨ ∃ z, seen z ∧ ∃ B ⊆ H \ K, (G.induce B).Connected ∧
      y ∈ B ∧ ∃ v ∈ B, G.Adj z v
  have init : ok x := .inl (Via.refl T hx)
  have step (u) (_ : u ∈ A) (v) (hv : v ∈ A) (e : G.Adj u v) (h : ok u) : ok v := by
    rcases h with s | ⟨z,sz,B,b,c,hu,edge⟩
    · by_cases vk : v ∈ K
      · exact .inl (Via.step s ⟨hv,vk⟩ (torso_edge _ e))
      exact .inr ⟨u,s,{v},singleton_subset_iff.mpr ⟨sub hv,vk⟩,point G v,rfl,v,rfl,e⟩
    by_cases vk : v ∈ K
    · left
      by_cases same : z = v
      · exact same ▸ sz
      exact Via.step sz ⟨hv,vk⟩ (show T.Adj z v from
        ⟨same,.inr ⟨B,b,c,edge,u,hu,e.symm⟩⟩)
    obtain ⟨a,ha,ea⟩ := edge
    exact .inr ⟨z,sz,insert v B,insert_subset ⟨sub hv,vk⟩ b,
      insert_connected c hu e.symm,.inl rfl,a,.inr ha,ea⟩
  apply Via.gather hx
  intro y hy
  rcases propagate conn hx.1 init step hy.1 with h | ⟨_,_,_,b,_,mem,_⟩
  · exact h
  exact ((b mem).2 hy.2).elim

/-- Disjointness is preserved by projection because each shadow is a
subset of the original support. -/
theorem unshadow {D O : Set V} {p : ℕ} {f : Fin p → V} (sub : D ⊆ H)
    (dis : Disjoint D O) (inside : ∀ i, f i ∈ K)
    (nc : NoCross (torso G (H \ K)) (K \ O) f) : NoCross G D f := by
  have keep (P) (s : P ⊆ D) : P ∩ K ⊆ K \ O :=
    fun _ h => ⟨h.2,Set.disjoint_left.mp dis (s h.1)⟩
  intro i j k l ij jk kl P Q sp sq cp cq free a b c d
  exact nc i j k l ij jk kl _ _ (keep P sp) (keep Q sq)
    (shadow (sp.trans sub) cp ⟨_,a,inside _⟩) (shadow (sq.trans sub) cq ⟨_,c,inside _⟩)
    (free.mono inter_subset_left inter_subset_left)
    ⟨a,inside _⟩ ⟨b,inside _⟩ ⟨c,inside _⟩ ⟨d,inside _⟩

end GNRS.Flat
