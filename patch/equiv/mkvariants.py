#!/usr/bin/env python3
"""mkvariants.py UPSTREAM_punycode.c OUTDIR: var/punycode_U.c (C1), var/punycode_C2.c (osslpatch.py --no-fix) and var/punycode_C3.c (osslpatch.py)."""
import os
import shutil
import subprocess
import sys
import tempfile
here = os.path.dirname(os.path.abspath(__file__))
up, out = sys.argv[1], sys.argv[2]
shutil.copy(up, os.path.join(out, 'punycode_U.c'))
for name, args in (('C2', ['--no-fix']), ('C3', [])):
    with tempfile.TemporaryDirectory() as d:
        os.mkdir(os.path.join(d, 'crypto'))
        shutil.copy(up, os.path.join(d, 'crypto', 'punycode.c'))
        subprocess.check_call([sys.executable, os.path.join(here, '..', 'osslpatch.py')] + args, cwd=d)
        shutil.copy(os.path.join(d, 'crypto', 'punycode.c'), os.path.join(out, 'punycode_%s.c' % name))
print('variants written')
