import Proofs.Combinatorics.GNRSLiftOwner

/-!
# Lifting triangle-free models through order-three compressions

On the retained vertices the original branch sets are unchanged.
A path within a branch can be followed edge by edge through its
assigned components. For an adjacency between two branches the
last edge at the opposite attachment witnesses adjacency in the
uncompressed graph.
-/

noncomputable section
open scoped Classical
namespace GNRS.Lift
open SimpleGraph Disc Set

variable {I V : Type*} {F : SimpleGraph I} {G H : SimpleGraph V}
  {D K C L S : Set V} {B : I → Set V} {i j k l : I} {x y z : V}

namespace Model

variable (M : Model F (torso G (D \ K)) K B)
    (small : Small G D K) (free : ∀ i j k, F.Adj i j → F.Adj j k → ¬ F.Adj k i)

include M small free

lemma follow [Finite V] (hx : x ∈ B i) (hy : y ∈ B i)
    (e : (torso G (D \ K)).Adj x y) : Via G (territory F G D K B i) x y := by
  have start : Via G (territory F G D K B i) x x := Via.refl G (.inl hx)
  rcases M.link small free hx hy (.inl rfl) e with a|⟨C,c,t⟩
  · exact start.step (.inl hy) a
  have sub := or_self_iff.mp t
  obtain ⟨u,hu,l⟩ := c.left
  obtain ⟨v,hv,r⟩ := c.right
  exact ((start.step (sub hu) l).trans (Via.along c.conn sub hu hv)).step (.inl hy) r.symm

lemma connected [Finite V] (i : I) :
    (G.induce (territory F G D K B i)).Connected := by
  obtain ⟨x,hx⟩ := Disc.inhabited (M.conn i)
  let T := territory F G D K B i
  have walk (y : V) (hy : y ∈ B i) : Via G T x y := by
    refine propagate (P := Via G T x) (M.conn i) hx (Via.refl G (.inl hx)) ?_ hy
    exact fun _ a _ b e p => p.trans (M.follow small free a b e)
  apply Via.gather (show x ∈ T from .inl hx)
  rintro y (h|⟨a,b⟩)
  · exact walk y h
  obtain ⟨u,⟨_,v,hv,uv⟩,hu⟩ := (picked b).2
  have sub := lift_part b
  exact ((walk u hu).step (sub hv) uv).trans
    (Via.along (part_connected G a) sub hv (mem_part G a))

lemma adjacency [Finite V] (e : F.Adj i j) :
    Touch G (territory F G D K B i) (territory F G D K B j) := by
  obtain ⟨x,hx,y,hy,t⟩ := M.edge i j e
  rcases M.link small free hx hy (.inr e) t with a|⟨C,c,t|t⟩
  · exact ⟨x,.inl hx,y,.inl hy,a⟩
  · obtain ⟨v,hv,r⟩ := c.right
    exact ⟨v,t hv,y,.inl hy,r.symm⟩
  obtain ⟨u,hu,l⟩ := c.left
  exact ⟨x,.inl hx,u,t hu,l⟩

/-- No loss at all for triangle-free targets. In particular we
can use the same excluded biclique size through repeated compressions. -/
theorem lift [Finite V] (sub : K ⊆ D) :
    Model F G D (territory F G D K B) :=
  ⟨fun i _ h => h.elim (fun x => sub (M.inside i x)) (fun k => k.1.1),
    M.connected small free,fun _ _ ne => M.separate ne,fun _ _ e => M.adjacency small free e⟩

omit small free in
theorem exact_on_kept (i : I) : territory F G D K B i ∩ K = B i := by
  ext x
  exact ⟨fun h => h.1.resolve_right (fun a => a.1.2 h.2),
    fun h => ⟨.inl h,M.inside i h⟩⟩


#print axioms follow
#print axioms connected
#print axioms adjacency
#print axioms lift
#print axioms exact_on_kept

end Model
end GNRS.Lift
