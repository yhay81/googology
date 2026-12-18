import Googology.Notation.LabelledTree

/-!
# Vertices of the labelled trees in the Goucher bound

The spine consists of d + 1 green vertices. Its last vertex has a + b
blue children and one green subtree X. The first a blue children each
have a green child of their own.
-/
namespace Googology.Goucher

inductive V (d a b n : ℕ) where
  | spine (i : Fin (d+1))
  | blue (i : Fin (a+b))
  | tip (i : Fin a)
  | pay (i : Fin n)
  deriving DecidableEq

def color {d a b n : ℕ} : V d a b n → Fin 3
  | .blue _ => 0
  | _ => 1

def meet {d a b : ℕ} (X : LabelledTree 1) :
    V d a b X.size → V d a b X.size → V d a b X.size
  | .spine i, .spine j => .spine (min i j)
  | .spine i, _ => .spine i
  | _, .spine j => .spine j
  | .blue i, .blue j => if i = j then .blue i else .spine (Fin.last d)
  | .tip i, .tip j => if i = j then .tip i else .spine (Fin.last d)
  | .blue i, .tip j => if i.val = j.val then .blue i else .spine (Fin.last d)
  | .tip j, .blue i => if i.val = j.val then .blue i else .spine (Fin.last d)
  | .pay i, .pay j => .pay (X.ancestry.inf i j)
  | _, _ => .spine (Fin.last d)

end Googology.Goucher
