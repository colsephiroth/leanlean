A number of two or four bytes works in a list and in an `Option`, and not in a structure next to other things. That goes for a letter too.

## Where to start

- **See it fail:** compile these two:

  ```lean
  structure Pixel where
    x    : UInt32
    y    : UInt32
    tags : List Nat

  def Pixel.both (p : Pixel) : List UInt32 := [p.x, p.y]
  def corner (x : UInt32) : Pixel := ⟨x, x, []⟩
  ```

- **Where it stops:** `LeanLean/Compiler/Making.lean`: "So far I can only load numbers of one or eight bytes from a value". For making one, it's "So far I can't make a cell with a number of 4 boxes in it."
- **The pattern:** right above the first of those is how one byte gets loaded: `Pool.getByte`, `Fine.bool_can`, `Fine.which_can`.
- **Two ways to go:** our chips only have instructions that load and store one byte or eight. Four bytes can be four loads of one byte, put together with `<<<` and `|||`, and then there's nothing new to trust. Or `LeanLean/Machine/X86.lean` and `Arm.lean` get a new instruction each, which is faster and has to be compared with real chips. Start with the first way.
- **Where the parts lie:** `LeanLean/Machine/LeanLayout.lean` knows that already.

## Done when

- `Pixel.both` and `corner` compile, and so does a structure with a `Char` and a `UInt16` in it, for both chips.
- `static_scalar_fields` and `uset` in `Corpus/programs/compile` get past this error.
