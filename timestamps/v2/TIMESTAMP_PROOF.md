# Cryptographic Timestamp Proof — paper_thermal-hubbard-neel-pair-odlro (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_thermal-hubbard-neel-pair-odlro (v2)`
- **Proof Package Generated:** `2026-12-23 03:30:25 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `c6cd907d3847bbb3c151d1dbaebdb238a1cab91af4605408fdceb591ed6df3dc`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:30:19 UTC** (signed by DigiCert, serial `0x946EC672A95D4187BAC1318DBAEB5DA8`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `thermal_hubbard_neel_pair_odlro_v2_frozen.pdf` | 810,819 | `7e5669b45e8a8c0786ad8ccde34e24e5b72886fe91b73767c7022ed00e2ba412` |
| `thermal_hubbard_neel_pair_odlro_v2.tex` | 137,441 | `1532e5613e3494550493f6ce6e199bdee630a251206eb9ba6368df7d8fbd0da0` |
| `thermal_hubbard_neel_pair_odlro_v2_source.zip` | 47,489 | `0e99b9f6351d9f76323a9aa6c99a78af20570a91b8b8f0e0de16343c03b53112` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `c6cd907d3847bbb3c151d1dbaebdb238a1cab91af4605408fdceb591ed6df3dc`) at **`2026-12-23 03:30:19 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `thermal_hubbard_neel_pair_odlro_v2_frozen.pdf.tsr` certifies `thermal_hubbard_neel_pair_odlro_v2_frozen.pdf` (SHA-256 `7e5669b45e8a8c0786ad8ccde34e24e5b72886fe91b73767c7022ed00e2ba412`) at **`2026-12-23 03:30:19 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `c6cd907d3847bbb3c151d1dbaebdb238a1cab91af4605408fdceb591ed6df3dc`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `thermal_hubbard_neel_pair_odlro_v2_frozen.pdf.ots` certifies `thermal_hubbard_neel_pair_odlro_v2_frozen.pdf` (SHA-256 `7e5669b45e8a8c0786ad8ccde34e24e5b72886fe91b73767c7022ed00e2ba412`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550684
- **GitHub:** https://github.com/david44hello/paper_thermal-hubbard-neel-pair-odlro/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550684`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_thermal-hubbard-neel-pair-odlro/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_thermal-hubbard-neel-pair-odlro`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `thermal_hubbard_neel_pair_odlro_v2_frozen.pdf` and `thermal_hubbard_neel_pair_odlro_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
