"""Write the complete verification as one Lean source importing only Init."""
from pathlib import Path
import re
import sys


root = Path(__file__).parent
parts = ['''import Init

/-!
# Order completeness of the untyped lambda calculus

Lean 4.36.0. The main statements are `Selinger.order_complete` and
`Selinger.closed_order_complete`. See `Selinger.noChain` for the algebraic
theorem and `Selinger.realize` for the version with a prescribed poset.
-/

set_option autoImplicit false
''']
seen = set()


def expand(module):
    if module in seen:
        return
    seen.add(module)
    path = root / (module.replace('.', '/') + '.lean')
    source = path.read_text()
    for name in re.findall(r'^import (Selinger[.\w]*)', source, re.M):
        expand(name)
    body = re.sub(r'^import .*', '', source, flags=re.M).strip()
    parts.append(f'/-! ## {module} -/\n\nsection\n\n{body}\n\nend\n')


expand('Audit')
output = Path(sys.argv[1]) if len(sys.argv) > 1 else root / 'OrderCompleteness.lean'
output.write_text('\n'.join(parts))
