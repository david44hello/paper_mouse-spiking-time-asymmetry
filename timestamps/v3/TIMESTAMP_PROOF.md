# Cryptographic Timestamp Proof — paper_mouse-spiking-time-asymmetry (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mouse-spiking-time-asymmetry (v3)`
- **Proof Package Generated:** `2026-12-24 03:26:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `d62838b92feaffe581c8613e6402bdbf61b789a9bb23e77c932065727161100b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 03:26:21 UTC** (signed by DigiCert, serial `0x173EE87E237A4B30F74168DD485EFCA1`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 03:26 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `mouse_spiking_time_asymmetry_v3.pdf` | 1,016,890 | `6b9afb43f42242db77545946f11f8e68532910c8cd49b23c257454db4ba981ce` |
| `mouse_spiking_time_asymmetry_v3.tex` | 152,746 | `50f9ac781249f9903021cfc289e0cef9235d0bbf3da5609ffe69e2b60153547d` |
| `mouse_spiking_time_asymmetry_v3_source.zip` | 343,330 | `fb719df054b89a67d0e7f810a87ad8c0515334ca4525d1e61e6edafef33f8ea6` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `d62838b92feaffe581c8613e6402bdbf61b789a9bb23e77c932065727161100b`) at **`2026-12-24 03:26:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `mouse_spiking_time_asymmetry_v3.pdf.tsr` certifies `mouse_spiking_time_asymmetry_v3.pdf` (SHA-256 `6b9afb43f42242db77545946f11f8e68532910c8cd49b23c257454db4ba981ce`) at **`2026-12-24 03:26:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `d62838b92feaffe581c8613e6402bdbf61b789a9bb23e77c932065727161100b`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:26 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `mouse_spiking_time_asymmetry_v3.pdf.ots` certifies `mouse_spiking_time_asymmetry_v3.pdf` (SHA-256 `6b9afb43f42242db77545946f11f8e68532910c8cd49b23c257454db4ba981ce`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:26 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25454529
- **GitHub:** https://github.com/david44hello/paper_mouse-spiking-time-asymmetry/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25454529`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_mouse-spiking-time-asymmetry/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_mouse-spiking-time-asymmetry`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_mouse-spiking-time-asymmetry (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `mouse_spiking_time_asymmetry_v3.pdf` and `mouse_spiking_time_asymmetry_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
