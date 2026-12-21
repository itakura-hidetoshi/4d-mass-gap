import unittest
import lean_paired_r14 as r


class Tests(unittest.TestCase):
    def test_runner_and_receipt(self):
        a = dict(id=1,runner_name='a',runner_id=2,audit={'a':1},stable={'x':1})
        b = dict(a,id=3,runner_id=4,runner_name='b')
        r.compare(a,b)
        for key in ('id','runner_name','runner_id'):
            with self.assertRaises(ValueError):
                r.compare(a,{**b,key:a[key]})
        for key in ('audit','stable'):
            with self.assertRaises(ValueError):
                r.compare(a,{**b,key:{}})

    def test_pack_location(self):
        for path in ('/etc/passwd','../pack.json','diagnostics/pz37a/path-r1-v1/../pack-r1.json'):
            with self.assertRaises(ValueError):
                r.load(None,path)

    def test_no_math_in_infrastructure_scope(self):
        self.assertFalse(any(p.startswith('MGAP4D') or p.endswith('.lean') for p in r.CI_PATHS))
        self.assertNotIn('scripts/check_changed_lean.sh',r.CI_PATHS)


if __name__ == '__main__':
    unittest.main()
