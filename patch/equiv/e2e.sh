#!/usr/bin/env bash
# patch/equiv/e2e.sh: `openssl verify` on a CA with nameConstraints and a leaf with an SmtpUTF8Mailbox, upstream against the patched
# library (mkpatched.sh).  xn--e28h is U+1F600.  With D1 exactly the rows of its trigger differ (C1 to C6, B1, B2), and on every row whose
# constraint has a prefix not in lowercase the patched result is upstream's on that constraint with the prefix in lowercase; in the
# c2 lane no row differs.  It exits 1 otherwise.
. "$(dirname "$0")/env.sh"
export OPENSSL_CONF=/dev/null
U=$W/build-rel/apps/openssl; P=$W/build-pat/apps/openssl; T=$W/t/e2e; mkdir -p $T; cd $T
SMILE=$(printf '\xf0\x9f\x98\x80')
$U genpkey -algorithm ec -pkeyopt ec_paramgen_curve:P-256 -out k.pem 2>/dev/null
res() { "$1" verify -CAfile ca.pem ee.pem 2>&1 | grep -E "error [0-9]+|: OK" | tail -1 | sed -E 's/.*error ([0-9]+) at.*: ?/error \1: /; s/^ee.pem: //'; }
mk() { nc=$1; mb=$2
  cat > ca.cnf <<C
[req]
distinguished_name=dn
x509_extensions=v3
prompt=no
[dn]
CN=CA
[v3]
basicConstraints=critical,CA:TRUE
keyUsage=critical,keyCertSign
nameConstraints=critical,$nc
C
  cat > ee.cnf <<C
[v3]
subjectAltName=@san
[san]
otherName.1=1.3.6.1.5.5.7.8.9;FORMAT:UTF8,UTF8:$mb
C
  rm -f ca.pem ee.pem ee.csr
  $U req -new -x509 -key k.pem -config ca.cnf -days 30 -out ca.pem 2>/dev/null || { echo "$n: CA creation failed"; bad="$bad $n"; return 1; }
  $U req -new -key k.pem -subj / -config ca.cnf -out ee.csr 2>/dev/null
  $U x509 -req -in ee.csr -CA ca.pem -CAkey k.pem -extfile ee.cnf -extensions v3 -days 10 -out ee.pem 2>/dev/null
  [ -s ee.pem ] || { echo "$n: leaf creation failed"; bad="$bad $n"; return 1; }
  got=$($U x509 -in ee.pem -noout -ext subjectAltName 2>/dev/null | tail -1 | sed 's/.*Mailbox://')
  [ "$got" = "$mb" ] || { echo "$n: MAILBOX MISMATCH [$got] [$mb]"; bad="$bad $n"; }
}
row() { n=$1
  mk "$2" "$3" || return
  a=$(res $U); b=$(res $P); rows=$((rows+1))
  [ "$a" = "$b" ] || diffs="$diffs $n"
  printf '%-4s %-44s %s\n     upstream: %s\n     patched : %s\n' "$n" "$2" "$3" "$a" "$b"
  low=${2//XN--/xn--}
  if [ "$LANE" != c2 ] && [ "$low" != "$2" ]; then
    mk "$low" "$3" || return
    c=$(res $U); lowered=$((lowered+1))
    printf '     lowercase on upstream: %s\n' "$c"
    [ "$c" = "$b" ] || bad="$bad $n"
  fi
}
rows=0; lowered=0; diffs=""; bad=""
row C1 "excluded;email:XN--e28h.example" "u@$SMILE.example"
row C2 "permitted;email:XN--e28h.example" "u@$SMILE.example"
row C3 "permitted;email:XN--e28h.example" "u@xn--e28h.example"
row C4 "excluded;email:XN--e28h.example" "u@xn--e28h.example"
row C5 "excluded;email:XN--!!.example" "u@other.example"
row C6 "permitted;email:XN--!!.example,permitted;email:other.example" "u@other.example"
row C7 "permitted;email:XN--e28h.example" "u@other.example"
row L1 "excluded;email:xn--e28h.example" "u@$SMILE.example"
row L2 "permitted;email:xn--e28h.example" "u@$SMILE.example"
row L3 "excluded;email:xn--!!.example" "u@other.example"
row L4 "permitted;email:example.org" "u@example.org"
row L5 "excluded;email:xn--e28h.example" "u@xn--e28h.example"
row L6 "permitted;email:xn--e28h.example" "u@xn--e28h.example"
# the ulabel[256] buffer of nc_email_eai: 95 octets that decode to 328, and 258 octets that decode to 252
row B1 "excluded;email:XN--e28h$(printf 'a%.0s' $(seq 79)).example" "u@other.example"
row B2 "excluded;email:XN--$(printf 'a%.0s' $(seq 250))-$(python3 -c "print(('a'*250+'\u00e9').encode('punycode').decode()[251:])")" "u@other.example"
row E1 "permitted;email:.XN--e28h.example" "u@a.$SMILE.example"
row E2 "permitted;email:.xn--e28h.example" "u@a.$SMILE.example"
want=" C1 C2 C3 C4 C5 C6 B1 B2"; [ "$LANE" = c2 ] && want=""
echo "$rows rows, these differ:${diffs:- none} (lane $LANE)"
echo "$lowered rows checked against upstream on the lowercase prefix, these disagree or could not run:${bad:- none}"
[ "$diffs" = "$want" ] && [ -z "$bad" ]
