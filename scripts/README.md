# Python certificates

[Research guide](../README.md) · [Notes](../docs/README.md)

Run from the repository root with Python 3.9 or newer, using the standard library and assertions enabled. Keep these modules together for sibling imports. The checks verify the finite parts of the arguments. Analytic steps are explained in the linked notes.

| Scope | Entry points |
| --- | --- |
| [Nine-point certificate](../docs/nine-point.md) | [Contraction](verify_nine.py) · [Coefficient audit](audit_coefficients.py) · [Quartic audit](audit_quartic.py) · [Tensor helper](quartic_nine.py) |
| [Pinning](../docs/pins.md) | [Enumeration](verify_pins.py) · [Matrix checks](verify_pin_matrix.py) |
| [Eight-point certificate](../docs/simultaneous.md) | [Contraction](verify_simultaneous.py) |
| [Nested statistic](../docs/sharp.md) and [dimension](../docs/dimension.md) | [Pattern identities](verify_sharp.py) · [Dimension check](verify_dimension.py) |
| [Four](../docs/four-point.md#the-original-four-point-example) and [five](../docs/five-point.md) points | [Four-point check](verify.py) · [Five-point check](verify_five.py) |

~~~sh
python3 -B scripts/verify_nine.py
python3 -B scripts/audit_coefficients.py
python3 -B scripts/audit_quartic.py
python3 -B scripts/verify_pins.py
python3 -B scripts/verify_pin_matrix.py
python3 -B scripts/verify_simultaneous.py
python3 -B scripts/verify_sharp.py
python3 -B scripts/verify_dimension.py
python3 -B scripts/verify.py
python3 -B scripts/verify_five.py
~~~
