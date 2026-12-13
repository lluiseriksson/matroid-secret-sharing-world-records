#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=/srv/work/pc-main/scout-c73/matroid-ss-world-records/lean
cd /srv/work/pc-main/scout-c73/matroid-ss-world-records/lean
echo "=== Building CertF and CertQ in parallel ==="
(time lean -DwarningAsError=true -o CertF.olean CertF.lean && echo "CERT_F_OK") &
pidF=$!
(time lean -DwarningAsError=true -o CertQ.olean CertQ.lean && echo "CERT_Q_OK") &
pidQ=$!
wait $pidF
wait $pidQ
echo "=== Building MatroidSSWorldRecords ==="
time lean -DwarningAsError=true -o MatroidSSWorldRecords.olean MatroidSSWorldRecords.lean
echo "=== Running AuditAxioms ==="
lean -DwarningAsError=true AuditAxioms.lean
echo "ALL_LEAN_VERIFIED_OK"
