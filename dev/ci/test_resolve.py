import json
import unittest
from datetime import datetime, timezone, timedelta
from unittest.mock import patch
import resolve


class Publication(unittest.TestCase):
    def test_boundary(self):
        now = datetime(2026, 12, 8, tzinfo=timezone.utc)
        t = now - timedelta(hours=168)
        self.assertFalse(resolve.eligible((t + timedelta(microseconds=1)).isoformat(), now))
        self.assertTrue(resolve.eligible(t.isoformat(), now))
        self.assertTrue(resolve.eligible("2026-12-01T09:00:00+09:00", now))
        self.assertFalse(resolve.eligible(None, now))
        self.assertFalse(resolve.eligible("2026-12-01T00:00:00", now))

    def test_filtered_index(self):
        rows = [dict(pubtime="2026-12-01T00:00:00Z", yanked=False),
                dict(pubtime="2026-12-01T00:00:01Z", yanked=False),
                dict(pubtime="2026-12-01T00:00:00Z", yanked=True), dict(yanked=False)]
        with patch.object(resolve, "fetch", return_value=b'\n'.join(json.dumps(r).encode() for r in rows)):
            self.assertEqual(list(map(json.loads, resolve.allowed_rows(
                'cf/g-/cfg-if', datetime(2026, 12, 8, tzinfo=timezone.utc)))), rows[:1])


if __name__ == "__main__":
    unittest.main()
