"""Extract the unchanged project lemmas needed for the four-variable lower bound."""
import hashlib
import sys
from pathlib import Path

original = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(original).hexdigest() == 'dbd7100b0435f9be5d4d8985236d02bb94e0983d5bbb8d68dbc7349ceecaee20'
lines = original.decode().splitlines(keepends=True)

def portion(first, last):
    return ''.join(lines[first - 1:last])

Path('Elimination.lean').write_text(portion(1, 2) + portion(1732, 2937))
Path('Live1433.lean').write_text(portion(1, 1546))
Path('Four.lean').write_text(
    'import Live1433\n' + portion(3368, 3405)
    + 'end PEqualNP.Outside.L_meta_1433.Live\n'
    + '#print axioms PEqualNP.Outside.L_meta_1433.Live.fourLower2\n')
